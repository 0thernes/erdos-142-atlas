/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-8 Sovereign Crowns — Pillar 1C (`Wave8Crowns/GowersU3InverseZ.lean`):
Exact zero-Mathlib Gowers (1998) `U³` Inverse & Local Quadratic Correlation Theorem over `ℤ`:
1. Unwrapped prime-embedding `isFourAPFreeZ` and 4-slope 3-CS Gowers–von Neumann (`gvn_4slope_u3_bound`).
2. Balanced-function telescoping for 4-AP-free sets (`four_ap_free_large_u3`): `U³(f) ≥ P⁴ / (2¹¹² D³²)`.
3. Exact 2-CS + Parseval phase-graph extraction (`u3_to_phase_graph`): `|H| ≥ P / (8 K)` and
   `|H|³ ≤ (32768 K⁴) · modEnergy P H φ`.
4. Algebraic decoupling `2 t s = (t + s)² - t² - s²` + interval Parseval (`u3_to_local_quad_corr`)
   turning `phase_graph_to_linear_piece` into local quadratic correlation with ZERO square roots,
   ZERO `Real`, ZERO `Complex`, and ZERO Mathlib.
-/
import Wave8Crowns.BSGAndRuzsaModel

namespace Wave8Crowns.GowersU3InverseZ

open Wave8Crowns
open Wave8Crowns.AdditiveCore
open Wave8Crowns.BertrandPrimes
open Wave8Crowns.RationalFourier
open Wave8Crowns.RationalDFT
open Wave8Crowns.BohrSets
open Wave8Crowns.FourierHelpers
open Wave8Crowns.BSGAndRuzsaModel

/-- Right-multiplication monotonicity for `QRat` (mirrors `QRat.mul_le_mul_of_nonneg_left`). -/
theorem _root_.Wave8Crowns.QRat.mul_le_mul_of_nonneg_right {a b c : QRat}
    (hab : a ≤ b) (hc : QRat.zero ≤ c) : a * c ≤ b * c :=
  QRat.le_of_eqv_left (QRat.mul_comm_eqv a c)
    (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hc hab) (QRat.mul_comm_eqv c b))

/-- Right-distributivity of subtraction over multiplication for `QRat`. -/
theorem _root_.Wave8Crowns.QRat.sub_mul_eqv (a b c : QRat) : (a - b) * c ≈q a * c - b * c :=
  QRat.eqv_trans (QRat.mul_comm_eqv (a - b) c)
    (QRat.eqv_trans (QRat.mul_sub_eqv c a b) (QRat.eqv_sub_congr (QRat.mul_comm_eqv c a) (QRat.mul_comm_eqv c b)))

/-! ### Section 1: Generic Exact-Rational Sum, Bijection, and Cauchy–Schwarz Helpers -/

/-- Exact `QRat` Cauchy–Schwarz for unit-bounded weight `|a x| ≤ 1`:
    `(∑_{x ∈ l} a(x) b(x))² ≤ |l| * ∑_{x ∈ l} b(x)²`. -/
theorem rSum_mul_sq_le_of_unit {α : Type} (l : List α) (a b : α → QRat)
    (ha : ∀ x ∈ l, qAbs (a x) ≤ QRat.one) :
    rSum l (fun x => a x * b x) * rSum l (fun x => a x * b x) ≤
    QRat.ofNat l.length * rSum l (fun x => b x * b x) := by
  -- Use `normSq_gSum_le_rSum` on `ofReal (fun x => a x * b x)`.
  let f : α → GaussRat := fun x => ⟨a x * b x, QRat.zero⟩
  have hcs := normSq_gSum_le_rSum l f
  have hg_re : (gSum l f).re ≈q rSum l (fun x => a x * b x) := gSum_re_eqv l f
  have hg_im : (gSum l f).im ≈q QRat.zero := by
    have h1 : ∀ m : List α, (gSum m f).im ≈q QRat.zero := by
      intro m; induction m with
      | nil => exact QRat.eqv_refl _
      | cons x xs ih =>
        simp only [gSum, f]
        exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl QRat.zero) ih) (QRat.zero_add_eqv _)
    exact h1 l
  have hnorm_lhs : (gSum l f).normSq ≈q rSum l (fun x => a x * b x) * rSum l (fun x => a x * b x) := by
    unfold GaussRat.normSq
    have h1 := QRat.eqv_mul_congr hg_re hg_re
    have h2 : (gSum l f).im * (gSum l f).im ≈q QRat.zero := by
      have m := QRat.eqv_mul_congr hg_im hg_im
      exact QRat.eqv_trans m (by decide)
    exact QRat.eqv_trans (QRat.eqv_add_congr h1 h2) (QRat.add_zero_eqv _)
  have hterm : ∀ x ∈ l, (f x).normSq ≤ b x * b x := by
    intro x hx
    have hfn : (f x).normSq ≈q (a x * a x) * (b x * b x) := by
      unfold f GaussRat.normSq QRat.zero QRat.eqv
      let ax := a x; let bx := b x
      change ((ax.num * bx.num) * (ax.num * bx.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * (((ax.den * bx.den) * (ax.den * bx.den) : Nat) : Int)) *
          (((ax.den * ax.den) * (bx.den * bx.den) : Nat) : Int) =
        ((ax.num * ax.num) * (bx.num * bx.num)) * ((((ax.den * bx.den) * (ax.den * bx.den)) * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have ha_sq : a x * a x ≤ QRat.one := by
      have h1 := qAbs_sq_eqv (a x)
      have h2 := QRat.mul_le_mul_of_nonneg_left (qAbs_nonneg (a x)) (ha x hx)
      have h3 := QRat.mul_le_mul_of_nonneg_right (ha x hx) (by decide : QRat.zero ≤ QRat.one)
      exact QRat.le_of_eqv_left (QRat.eqv_symm h1) (QRat.le_trans h2 (QRat.le_of_eqv_right h3 (by decide)))
    have h4 := QRat.mul_le_mul_of_nonneg_right ha_sq (QRat.sq_nonneg (b x))
    exact QRat.le_of_eqv_left hfn (QRat.le_of_eqv_right h4 (QRat.one_mul_eqv _))
  have hrhs := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg l.length) (rSum_le_rSum l hterm)
  exact QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_symm hnorm_lhs) hcs) hrhs

/-- Exact `QRat` square of a sum: `(∑_{x ∈ l} f x)² = ∑_{x ∈ l} ∑_{y ∈ l} f x * f y`. -/
theorem rSum_sq_expand {α : Type} (l : List α) (f : α → QRat) :
    rSum l f * rSum l f ≈q rSum l (fun x => rSum l (fun y => f x * f y)) := by
  have s1 := rSum_eqv_congr l fun x _ => QRat.eqv_symm (rSum_mul_left l (f x) f)
  have s2 : rSum l (fun x => f x * rSum l f) ≈q rSum l f * rSum l f := by
    have t1 := rSum_eqv_congr l fun x _ => QRat.mul_comm_eqv (f x) (rSum l f)
    have t2 := rSum_mul_left l (rSum l f) f
    exact QRat.eqv_trans t1 t2
  exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_symm s1) s2)

/-- Exact `rSum` bijection reindex by cyclic shift `x ↦ (x + c) % P`. -/
theorem rSum_shift_range {P : Nat} (hP : 0 < P) (c : Nat) (f : Nat → QRat) :
    rSum (List.range P) (fun x => f ((x + c) % P)) ≈q rSum (List.range P) f :=
  rSum_reindex_range P (fun x => addMod P x c) (fun y => subMod P y c)
    (fun _ _ => addMod_lt hP _ _) (fun _ _ => subMod_lt hP _ _)
    (fun _ hx => subMod_addMod_cancel hP hx c) (fun _ hy => addMod_subMod_cancel hP hy c) f

/-- Exact `rSum` bijection reindex by cyclic negation-shift `x ↦ subMod P c x`. -/
theorem rSum_sub_range {P : Nat} (hP : 0 < P) (c : Nat) (f : Nat → QRat) :
    rSum (List.range P) (fun x => f (subMod P c x)) ≈q rSum (List.range P) f :=
  rSum_reindex_range P (fun x => subMod P c x) (fun y => subMod P c y)
    (fun _ _ => subMod_lt hP _ _) (fun _ _ => subMod_lt hP _ _)
    (fun x hx => by
      have h1 : addMod P (subMod P c (subMod P c x)) (subMod P c x) = c % P := by
        rw [subMod_eq_addMod_negMod, addMod_assoc, addMod_comm P (negMod P _) _, addMod_negMod_self hP _]
        unfold addMod; simp
      have h2 : addMod P x (subMod P c x) = c % P := by
        rw [addMod_comm, subMod_eq_addMod_negMod, addMod_assoc, addMod_comm P (negMod P x) x,
            addMod_negMod_self hP x]; unfold addMod; simp
      exact addMod_cancel_right hP (subMod_lt hP _ _) hx (subMod P c x) (h1.trans h2.symm))
    (fun y hy => by
      have h1 : addMod P (subMod P c (subMod P c y)) (subMod P c y) = c % P := by
        rw [subMod_eq_addMod_negMod, addMod_assoc, addMod_comm P (negMod P _) _, addMod_negMod_self hP _]
        unfold addMod; simp
      have h2 : addMod P y (subMod P c y) = c % P := by
        rw [addMod_comm, subMod_eq_addMod_negMod, addMod_assoc, addMod_comm P (negMod P y) y,
            addMod_negMod_self hP y]; unfold addMod; simp
      exact addMod_cancel_right hP (subMod_lt hP _ _) hy (subMod P c y) (h1.trans h2.symm)) f

/-- Exact modular inverse `inv` mod prime `P` for `1 ≤ a < P`: `1 ≤ inv < P` and `(a * inv) % P = 1`. -/
theorem exists_nat_inv_mod_prime {P a : Nat} (hP : IsPrimeNat P) (ha1 : 1 ≤ a) (haP : a < P) :
    ∃ inv : Nat, 1 ≤ inv ∧ inv < P ∧ (a * inv) % P = 1 := by
  have hP2 : 2 ≤ P := hP.1
  have hndvd : ¬ ((P : Int) ∣ (a : Int)) := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hka : a = P * k.natAbs := by
      have := congrArg Int.natAbs hk
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
    by_cases hk0 : k.natAbs = 0
    · rw [hk0, Nat.mul_zero] at hka; omega
    · have : P * 1 ≤ P * k.natAbs := Nat.mul_le_mul_left P (by omega); omega
  obtain ⟨u, hu⟩ := prime_exists_inv hP hndvd
  let inv : Nat := ((u % (P : Int) + (P : Int)) % (P : Int)).toNat
  have hinv_eq : (inv : Int) = (u % (P : Int) + (P : Int)) % (P : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hinv_lt : inv < P := by
    have := Int.emod_lt_of_pos (u % (P : Int) + (P : Int)) (by omega : (0 : Int) < (P : Int)); omega
  have hmul_mod : (a * inv) % P = 1 := by
    have hmod_u : ((a : Int) * u) % (P : Int) = 1 := by
      obtain ⟨k, hk⟩ := hu
      have heq : (a : Int) * u = 1 + (P : Int) * k := by omega
      rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have h1 : ((a * inv : Nat) : Int) % (P : Int) = 1 := by
      rw [Int.natCast_mul, Int.mul_emod, hinv_eq, Int.add_emod_right, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
      exact hmod_u
    have h2 : (((a * inv) % P : Nat) : Int) = (1 : Int) := by rw [Int.natCast_emod]; exact h1
    exact Int.ofNat.inj h2
  have hinv_pos : 1 ≤ inv := by
    by_cases h0 : inv = 0
    · rw [h0, Nat.mul_zero, Nat.zero_mod] at hmul_mod; omega
    · omega
  exact ⟨inv, hinv_pos, hinv_lt, hmul_mod⟩

/-- Exact `rSum` bijection reindex by prime-modulus scaling `x ↦ (a * x) % P` (`1 ≤ a < P`). -/
theorem rSum_scale_range {P a : Nat} (hP : IsPrimeNat P) (ha1 : 1 ≤ a) (haP : a < P)
    (f : Nat → QRat) :
    rSum (List.range P) (fun x => f ((a * x) % P)) ≈q rSum (List.range P) f := by
  have hPpos : 0 < P := by have := hP.1; omega
  obtain ⟨inv, _, _, hinv⟩ := exists_nat_inv_mod_prime hP ha1 haP
  refine rSum_reindex_range P (fun x => (a * x) % P) (fun y => (inv * y) % P)
    (fun _ _ => Nat.mod_lt _ hPpos) (fun _ _ => Nat.mod_lt _ hPpos) ?_ ?_ f
  · intro x hx
    calc (inv * ((a * x) % P)) % P = ((a * inv) * x) % P := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; grind
      _ = ((a * inv) % P * (x % P)) % P := Nat.mul_mod (a * inv) x P
      _ = x := by rw [hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  · intro y hy
    calc (a * ((inv * y) % P)) % P = ((a * inv) * y) % P := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; grind
      _ = ((a * inv) % P * (y % P)) % P := Nat.mul_mod (a * inv) y P
      _ = y := by rw [hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]

/-- Exact `gSum` bijection reindex on `List.range P` (mirrors `rSum_reindex_range`). -/
theorem gSum_perm_eqv {α : Type} {l1 l2 : List α} (hperm : l1.Perm l2) (f : α → GaussRat) :
    gSum l1 f ≈g gSum l2 f := by
  induction hperm with
  | nil => exact GaussRat.eqv_refl _
  | cons x _ ih => simp only [gSum]; exact GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih
  | swap x y xs =>
    simp only [gSum]
    exact GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.add_assoc_eqv _ _ _))
      (GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.add_comm_eqv _ _) (GaussRat.eqv_refl _))
        (GaussRat.add_assoc_eqv _ _ _))
  | trans _ _ ih1 ih2 => exact GaussRat.eqv_trans ih1 ih2

theorem gSum_map {α β : Type} (l : List α) (σ : α → β) (f : β → GaussRat) :
    gSum (l.map σ) f = gSum l (fun x => f (σ x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, gSum, ih]

theorem gSum_reindex_range (P : Nat) (σ τ : Nat → Nat)
    (hσ : ∀ x, x < P → σ x < P) (hτ : ∀ y, y < P → τ y < P)
    (hστ : ∀ x, x < P → τ (σ x) = x) (hτσ : ∀ y, y < P → σ (τ y) = y)
    (f : Nat → GaussRat) :
    gSum (List.range P) (fun x => f (σ x)) ≈g gSum (List.range P) f := by
  rw [← gSum_map]
  apply gSum_perm_eqv
  have hnd1 : ((List.range P).map σ).Nodup := by
    have haux : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < P) → (l.map σ).Nodup := by
      intro l hnd hlt; induction l with
      | nil => simp
      | cons a as ih =>
        have hc := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hc.2 (fun z hz => hlt z (by simp [hz]))⟩
        rw [List.mem_map] at hm; obtain ⟨b, hb, hba⟩ := hm
        have heq : b = a := by
          have := congrArg τ hba
          rwa [hστ b (hlt b (by simp [hb])), hστ a (hlt a (by simp))] at this
        subst heq; exact hc.1 hb
    exact haux (List.range P) List.nodup_range (fun x hx => List.mem_range.mp hx)
  exact (List.perm_ext_iff_of_nodup hnd1 List.nodup_range).mpr fun y => by
    constructor
    · intro hy; rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
      exact List.mem_range.mpr (hσ x (List.mem_range.mp hx))
    · intro hy; rw [List.mem_map]
      exact ⟨τ y, List.mem_range.mpr (hτ y (List.mem_range.mp hy)), hτσ y (List.mem_range.mp hy)⟩

theorem gSum_scale_range {P a : Nat} (hP : IsPrimeNat P) (ha1 : 1 ≤ a) (haP : a < P)
    (f : Nat → GaussRat) :
    gSum (List.range P) (fun x => f ((a * x) % P)) ≈g gSum (List.range P) f := by
  have hPpos : 0 < P := by have := hP.1; omega
  obtain ⟨inv, _, _, hinv⟩ := exists_nat_inv_mod_prime hP ha1 haP
  refine gSum_reindex_range P (fun x => (a * x) % P) (fun y => (inv * y) % P)
    (fun _ _ => Nat.mod_lt _ hPpos) (fun _ _ => Nat.mod_lt _ hPpos) ?_ ?_ f
  · intro x hx
    calc (inv * ((a * x) % P)) % P = ((a * inv) * x) % P := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; grind
      _ = ((a * inv) % P * (x % P)) % P := Nat.mul_mod (a * inv) x P
      _ = x := by rw [hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  · intro y hy
    calc (a * ((inv * y) % P)) % P = ((a * inv) * y) % P := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; grind
      _ = ((a * inv) % P * (y % P)) % P := Nat.mul_mod (a * inv) y P
      _ = y := by rw [hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]

theorem gSum_shift_range {P : Nat} (hP : 0 < P) (c : Nat) (f : Nat → GaussRat) :
    gSum (List.range P) (fun x => f ((x + c) % P)) ≈g gSum (List.range P) f :=
  gSum_reindex_range P (fun x => addMod P x c) (fun y => subMod P y c)
    (fun _ _ => addMod_lt hP _ _) (fun _ _ => subMod_lt hP _ _)
    (fun _ hx => subMod_addMod_cancel hP hx c) (fun _ hy => addMod_subMod_cancel hP hy c) f

/-- Unit-boundedness helper: if `|a| ≤ 1` and `|b| ≤ 1`, then `|a * b| ≤ 1`. -/
theorem qAbs_mul_le_one {a b : QRat} (ha : qAbs a ≤ QRat.one) (hb : qAbs b ≤ QRat.one) :
    qAbs (a * b) ≤ QRat.one := by
  have h1 := QRat.mul_le_mul_of_nonneg_left (qAbs_nonneg a) hb
  have h2 := QRat.mul_le_mul_of_nonneg_right ha (by decide : QRat.zero ≤ QRat.one)
  exact QRat.le_of_eqv_left (qAbs_mul_eqv a b)
    (QRat.le_trans h1 (QRat.le_of_eqv_right h2 (by decide)))

/-- Nonnegative `QRat` squaring monotonicity: `0 ≤ a ≤ b` ⇒ `a * a ≤ b * b`. -/
theorem qrat_sq_le_sq {a b : QRat} (ha : QRat.zero ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b :=
  QRat.le_trans (QRat.mul_le_mul_of_nonneg_left ha hab)
    (QRat.mul_le_mul_of_nonneg_right hab (QRat.le_trans ha hab))

/-! ### Section 2: 4-AP-Free Definition & Generic 4-Slope 3-CS Gowers–von Neumann -/

/-- Exact textbook definition of a 4-AP-free subset `A ⊆ {0, ..., N - 1}` over `ℤ`. -/
def isFourAPFreeZ (N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ a ∈ A, a < N) ∧
  ∀ x d : Nat, 1 ≤ d → x ∈ A → x + d ∈ A → x + 2 * d ∈ A → x + 3 * d ∈ A → False

/-- 4-slope linear form `∑_{x, d < P} g₀(x + s₀ d) g₁(x + s₁ d) g₂(x + s₂ d) g₃(x + s₃ d)`. -/
def slopeForm (P s₀ s₁ s₂ s₃ : Nat) (g₀ g₁ g₂ g₃ : Nat → QRat) : QRat :=
  rSum (List.range P) (fun x => rSum (List.range P) (fun d =>
    g₀ ((x + s₀ * d) % P) * g₁ ((x + s₁ * d) % P) *
    g₂ ((x + s₂ * d) % P) * g₃ ((x + s₃ * d) % P)))

/-- Multiplicative discrete derivative `(Δ_h f)(x) = f(x) * f((x + h) % P)`. -/
def diffFunc (P h : Nat) (f : Nat → QRat) : Nat → QRat :=
  fun x => f x * f ((x + h) % P)

/-- Unnormalized `U²` quartic sum `∑_{x, h₁, h₂ < P} g(x) g(x+h₁) g(x+h₂) g(x+h₁+h₂)`. -/
def U2Raw (P : Nat) (g : Nat → QRat) : QRat :=
  rSum (List.range P) (fun x => rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ =>
    g x * g ((x + h₁) % P) * g ((x + h₂) % P) * g ((x + h₁ + h₂) % P))))

/-- Unnormalized `U³` Gowers uniformity sum `∑_{h < P} U²(Δ_h f)`. -/
def U3Raw (P : Nat) (f : Nat → QRat) : QRat :=
  rSum (List.range P) (fun h => U2Raw P (diffFunc P h f))

theorem diffFunc_unit {P h : Nat} (hP : 0 < P) {f : Nat → QRat}
    (hf : ∀ x, x < P → qAbs (f x) ≤ QRat.one) :
    ∀ x, x < P → qAbs (diffFunc P h f x) ≤ QRat.one :=
  fun x hx => qAbs_mul_le_one (hf x hx) (hf _ (Nat.mod_lt _ hP))

/-- Helper: double-sum Cauchy–Schwarz on `List.range P × List.range P` with unit weight. -/
private theorem rSum2_mul_sq_le_of_unit (P : Nat) (a b : Nat → Nat → QRat)
    (ha : ∀ i < P, ∀ j < P, qAbs (a i j) ≤ QRat.one) :
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => a i j * b i j)) *
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => a i j * b i j)) ≤
    QRat.ofNat (P * P) * rSum (List.range P) (fun i => rSum (List.range P) (fun j => b i j * b i j)) := by
  let S : Nat → QRat := fun i => rSum (List.range P) (fun j => a i j * b i j)
  have h1 := rSum_mul_sq_le_of_unit (List.range P) (fun _ => QRat.one) S (fun _ _ => by decide)
  have h1' : rSum (List.range P) S * rSum (List.range P) S ≤ QRat.ofNat P * rSum (List.range P) (fun i => S i * S i) := by
    have heq := QRat.eqv_symm (rSum_eqv_congr (List.range P) fun i _ => QRat.one_mul_eqv (S i))
    rw [List.length_range] at h1
    exact QRat.le_of_eqv_left (QRat.eqv_mul_congr heq heq) h1
  have h2 : ∀ i ∈ List.range P, S i * S i ≤ QRat.ofNat P * rSum (List.range P) (fun j => b i j * b i j) := by
    intro i hi
    have hci := rSum_mul_sq_le_of_unit (List.range P) (a i) (b i) (fun j hj => ha i (List.mem_range.mp hi) j (List.mem_range.mp hj))
    rwa [List.length_range] at hci
  have hsum := rSum_le_rSum (List.range P) h2
  have hpull := rSum_mul_left (List.range P) (QRat.ofNat P) (fun i => rSum (List.range P) (fun j => b i j * b i j))
  have h3 := QRat.le_trans h1' (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) (QRat.le_of_eqv_right hsum hpull))
  have hre : QRat.ofNat P * (QRat.ofNat P * rSum (List.range P) (fun i => rSum (List.range P) (fun j => b i j * b i j))) ≈q
      QRat.ofNat (P * P) * rSum (List.range P) (fun i => rSum (List.range P) (fun j => b i j * b i j)) := by
    unfold QRat.eqv QRat.ofNat; let R := rSum (List.range P) (fun i => rSum (List.range P) (fun j => b i j * b i j))
    change ((P : Int) * ((P : Int) * R.num)) * ((1 * R.den : Nat) : Int) =
      (((P * P : Nat) : Int) * R.num) * ((1 * (1 * R.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_right h3 hre

/-- Helper: triple-sum Cauchy–Schwarz on `(List.range P)³` with unit weight. -/
private theorem rSum3_mul_sq_le_of_unit (P : Nat) (a b : Nat → Nat → Nat → QRat)
    (ha : ∀ i < P, ∀ j < P, ∀ k < P, qAbs (a i j k) ≤ QRat.one) :
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => a i j k * b i j k))) *
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => a i j k * b i j k))) ≤
    QRat.ofNat (P * P * P) *
      rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => b i j k * b i j k))) := by
  let S : Nat → QRat := fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => a i j k * b i j k))
  have h1 := rSum_mul_sq_le_of_unit (List.range P) (fun _ => QRat.one) S (fun _ _ => by decide)
  have h1' : rSum (List.range P) S * rSum (List.range P) S ≤ QRat.ofNat P * rSum (List.range P) (fun i => S i * S i) := by
    have heq := QRat.eqv_symm (rSum_eqv_congr (List.range P) fun i _ => QRat.one_mul_eqv (S i))
    rw [List.length_range] at h1
    exact QRat.le_of_eqv_left (QRat.eqv_mul_congr heq heq) h1
  have h2 : ∀ i ∈ List.range P, S i * S i ≤
      QRat.ofNat (P * P) * rSum (List.range P) (fun j => rSum (List.range P) (fun k => b i j k * b i j k)) :=
    fun i hi => rSum2_mul_sq_le_of_unit P (a i) (b i) (fun j hj k hk => ha i (List.mem_range.mp hi) j hj k hk)
  have hsum := rSum_le_rSum (List.range P) h2
  have hpull := rSum_mul_left (List.range P) (QRat.ofNat (P * P))
    (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => b i j k * b i j k)))
  have h3 := QRat.le_trans h1' (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) (QRat.le_of_eqv_right hsum hpull))
  have hre : QRat.ofNat P * (QRat.ofNat (P * P) *
        rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => b i j k * b i j k)))) ≈q
      QRat.ofNat (P * P * P) *
        rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => b i j k * b i j k))) := by
    unfold QRat.eqv QRat.ofNat; let R := rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => b i j k * b i j k)))
    change ((P : Int) * (((P * P : Nat) : Int) * R.num)) * ((1 * R.den : Nat) : Int) =
      (((P * P * P : Nat) : Int) * R.num) * ((1 * (1 * R.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_right h3 hre

/-- Helper: `((a + b) % P + c) % P = (a + b + c) % P`. -/
private theorem add_mod_add_eq (P a b c : Nat) : ((a + b) % P + c) % P = (a + b + c) % P := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **Generic 4-Slope 3-CS Gowers–von Neumann Theorem (`gvn_4slope_u3_bound`):**
    For prime `P`, ANY 4 pairwise distinct slopes `s₀, s₁, s₂, s₃ < P`, and unit-bounded
    `g₀, g₁, g₂, g₃ : Nat → QRat`, letting `F := slopeForm P s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃`:
    `((F²)²)² ≤ P¹² * U3Raw P g₃`! -/
theorem gvn_4slope_u3_bound {P s₀ s₁ s₂ s₃ : Nat} (hP : IsPrimeNat P)
    (hs₀ : s₀ < P) (hs₁ : s₁ < P) (hs₂ : s₂ < P) (hs₃ : s₃ < P)
    (_h01 : s₀ ≠ s₁) (_h02 : s₀ ≠ s₂) (h03 : s₀ ≠ s₃)
    (_h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (g₀ g₁ g₂ g₃ : Nat → QRat)
    (hg₀ : ∀ x, x < P → qAbs (g₀ x) ≤ QRat.one)
    (hg₁ : ∀ x, x < P → qAbs (g₁ x) ≤ QRat.one)
    (hg₂ : ∀ x, x < P → qAbs (g₂ x) ≤ QRat.one)
    (_hg₃ : ∀ x, x < P → qAbs (g₃ x) ≤ QRat.one) :
    let F := slopeForm P s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃
    let F2 := F * F
    let F4 := F2 * F2
    F4 * F4 ≤ QRat.ofNat (P ^ 12) * U3Raw P g₃ := by
  dsimp only
  have hPpos : 0 < P := by have := hP.1; omega
  let F := slopeForm P s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃
  -- Relative slopes mod `P`:
  let t₁ := subMod P s₁ s₀
  let t₂ := subMod P s₂ s₀
  let t₃ := subMod P s₃ s₀
  let u₂ := subMod P s₂ s₁
  let u₃ := subMod P s₃ s₁
  let v₃ := subMod P s₃ s₂
  have ht₃_pos : 1 ≤ t₃ ∧ t₃ < P := by
    refine ⟨?_, subMod_lt hPpos _ _⟩
    by_cases h0 : t₃ = 0
    · exfalso; have h1 := addMod_subMod_cancel hPpos hs₃ s₀
      change addMod P t₃ s₀ = s₃ at h1
      rw [h0, addMod_zero_left hs₀] at h1; exact h03 h1
    · omega
  have hu₃_pos : 1 ≤ u₃ ∧ u₃ < P := by
    refine ⟨?_, subMod_lt hPpos _ _⟩
    by_cases h0 : u₃ = 0
    · exfalso; have h1 := addMod_subMod_cancel hPpos hs₃ s₁
      change addMod P u₃ s₁ = s₃ at h1
      rw [h0, addMod_zero_left hs₁] at h1; exact h13 h1
    · omega
  have hv₃_pos : 1 ≤ v₃ ∧ v₃ < P := by
    refine ⟨?_, subMod_lt hPpos _ _⟩
    by_cases h0 : v₃ = 0
    · exfalso; have h1 := addMod_subMod_cancel hPpos hs₃ s₂
      change addMod P v₃ s₂ = s₃ at h1
      rw [h0, addMod_zero_left hs₂] at h1; exact h23 h1
    · omega
  have hsub_add : ∀ a b y d : Nat, b < P → a < P →
      (subMod P y (b * d) + a * d) % P = (y + subMod P a b * d) % P := by
    intro a b y d hb ha
    have h1 : (b + subMod P a b) % P = a := by
      rw [Nat.add_comm]; exact addMod_subMod_cancel hPpos ha b
    have hmul : (b * d + subMod P a b * d) % P = (a * d) % P := by
      calc (b * d + subMod P a b * d) % P = ((b + subMod P a b) * d) % P := by rw [← Nat.add_mul]
        _ = (((b + subMod P a b) % P) * d) % P := (Nat.mod_mul_mod ..).symm
        _ = (a * d) % P := by rw [h1]
    have h2 : addMod P (subMod P y (b * d)) (b * d) = y % P := by
      rw [subMod_eq_addMod_negMod, addMod_assoc, addMod_comm P (negMod P _) _, addMod_negMod_self hPpos _]
      unfold addMod; simp
    calc (subMod P y (b * d) + a * d) % P
        = (subMod P y (b * d) + (a * d) % P) % P := by rw [Nat.add_mod_mod]
      _ = (subMod P y (b * d) + (b * d + subMod P a b * d) % P) % P := by rw [hmul]
      _ = ((subMod P y (b * d) + b * d) % P + subMod P a b * d) % P := by
          rw [Nat.add_mod_mod, ← Nat.add_assoc, add_mod_add_eq]
      _ = (y % P + subMod P a b * d) % P := by change (addMod P (subMod P y (b * d)) (b * d) + _) % P = _; rw [h2]
      _ = (y + subMod P a b * d) % P := by rw [Nat.mod_add_mod]
  -- Step 1: Shift `y = (x + s₀ d) % P` (`x = subMod P y (s₀ d)`) and apply CS #1 eliminating `g₀(y)`.
  have hF_shift : F ≈q rSum (List.range P) (fun y => g₀ y *
      rSum (List.range P) (fun d => g₁ ((y + t₁ * d) % P) * g₂ ((y + t₂ * d) % P) * g₃ ((y + t₃ * d) % P))) := by
    have s1 := rSum_swap (List.range P) (List.range P) (fun x d =>
      g₀ ((x + s₀ * d) % P) * g₁ ((x + s₁ * d) % P) * g₂ ((x + s₂ * d) % P) * g₃ ((x + s₃ * d) % P))
    have s2 : ∀ d ∈ List.range P,
        rSum (List.range P) (fun x => g₀ ((x + s₀ * d) % P) * g₁ ((x + s₁ * d) % P) * g₂ ((x + s₂ * d) % P) * g₃ ((x + s₃ * d) % P)) ≈q
        rSum (List.range P) (fun y => g₀ y * (g₁ ((y + t₁ * d) % P) * g₂ ((y + t₂ * d) % P) * g₃ ((y + t₃ * d) % P))) := by
      intro d _
      have hr := rSum_shift_range hPpos (s₀ * d) (fun y =>
        g₀ y * (g₁ ((y + t₁ * d) % P) * g₂ ((y + t₂ * d) % P) * g₃ ((y + t₃ * d) % P)))
      refine QRat.eqv_trans (rSum_eqv_congr (List.range P) fun x hx => ?_) hr
      have hxlt := List.mem_range.mp hx
      have heq1 : ((x + s₀ * d) % P + t₁ * d) % P = (x + s₁ * d) % P := by
        have := hsub_add s₁ s₀ ((x + s₀ * d) % P) d hs₀ hs₁
        have hcan : subMod P ((x + s₀ * d) % P) (s₀ * d) = x := subMod_addMod_cancel hPpos hxlt (s₀ * d)
        rw [hcan] at this; exact this.symm
      have heq2 : ((x + s₀ * d) % P + t₂ * d) % P = (x + s₂ * d) % P := by
        have := hsub_add s₂ s₀ ((x + s₀ * d) % P) d hs₀ hs₂
        have hcan : subMod P ((x + s₀ * d) % P) (s₀ * d) = x := subMod_addMod_cancel hPpos hxlt (s₀ * d)
        rw [hcan] at this; exact this.symm
      have heq3 : ((x + s₀ * d) % P + t₃ * d) % P = (x + s₃ * d) % P := by
        have := hsub_add s₃ s₀ ((x + s₀ * d) % P) d hs₀ hs₃
        have hcan : subMod P ((x + s₀ * d) % P) (s₀ * d) = x := subMod_addMod_cancel hPpos hxlt (s₀ * d)
        rw [hcan] at this; exact this.symm
      rw [heq1, heq2, heq3]
      exact QRat.eqv_trans (QRat.mul_assoc_eqv _ _ _)
        (QRat.eqv_trans (QRat.mul_assoc_eqv _ _ _)
          (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))))
    have s3 := rSum_eqv_congr (List.range P) s2
    have s4 := rSum_swap (List.range P) (List.range P) (fun d y =>
      g₀ y * (g₁ ((y + t₁ * d) % P) * g₂ ((y + t₂ * d) % P) * g₃ ((y + t₃ * d) % P)))
    have s5 := rSum_eqv_congr (List.range P) fun y _ =>
      rSum_mul_left (List.range P) (g₀ y) (fun d => g₁ ((y + t₁ * d) % P) * g₂ ((y + t₂ * d) % P) * g₃ ((y + t₃ * d) % P))
    exact QRat.eqv_trans s1 (QRat.eqv_trans s3 (QRat.eqv_trans s4 s5))
  let B₁ : Nat → QRat := fun y =>
    rSum (List.range P) (fun d => g₁ ((y + t₁ * d) % P) * g₂ ((y + t₂ * d) % P) * g₃ ((y + t₃ * d) % P))
  have hCS1 : F * F ≤ QRat.ofNat P * rSum (List.range P) (fun y => B₁ y * B₁ y) := by
    have hc := rSum_mul_sq_le_of_unit (List.range P) g₀ B₁ (fun y hy => hg₀ y (List.mem_range.mp hy))
    rw [List.length_range] at hc
    exact QRat.le_of_eqv_left (QRat.eqv_mul_congr hF_shift hF_shift) hc
  -- Expand `∑_y (B₁ y)²` by `d' = (d + h₁) % P`, then shift `z = (y + t₁ d) % P`!
  let C₁ : Nat → Nat → QRat := fun h₁ z =>
    rSum (List.range P) (fun d => diffFunc P (t₂ * h₁) g₂ ((z + u₂ * d) % P) *
                                  diffFunc P (t₃ * h₁) g₃ ((z + u₃ * d) % P))
  have hB1_eq : rSum (List.range P) (fun y => B₁ y * B₁ y) ≈q
      rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => diffFunc P (t₁ * h₁) g₁ z * C₁ h₁ z)) := by
    have e1 := rSum_eqv_congr (List.range P) fun y _ => rSum_sq_expand (List.range P)
      (fun d => g₁ ((y + t₁ * d) % P) * g₂ ((y + t₂ * d) % P) * g₃ ((y + t₃ * d) % P))
    -- Reindex inner `d'` as `(d + h₁) % P`:
    have e2 := rSum_eqv_congr (List.range P) fun y _ => rSum_eqv_congr (List.range P) fun d _ =>
      QRat.eqv_symm (rSum_shift_range hPpos d (fun d' =>
        (g₁ ((y + t₁ * d) % P) * g₂ ((y + t₂ * d) % P) * g₃ ((y + t₃ * d) % P)) *
        (g₁ ((y + t₁ * d') % P) * g₂ ((y + t₂ * d') % P) * g₃ ((y + t₃ * d') % P))))
    -- Regroup into `diffFunc` products:
    have e3 : ∀ y d h₁ : Nat,
        (g₁ ((y + t₁ * d) % P) * g₂ ((y + t₂ * d) % P) * g₃ ((y + t₃ * d) % P)) *
        (g₁ ((y + t₁ * ((h₁ + d) % P)) % P) * g₂ ((y + t₂ * ((h₁ + d) % P)) % P) * g₃ ((y + t₃ * ((h₁ + d) % P)) % P)) ≈q
        diffFunc P (t₁ * h₁) g₁ ((y + t₁ * d) % P) *
        (diffFunc P (t₂ * h₁) g₂ ((y + t₂ * d) % P) * diffFunc P (t₃ * h₁) g₃ ((y + t₃ * d) % P)) := by
      intro y d h₁
      have harg : ∀ t : Nat, (y + t * ((h₁ + d) % P)) % P = ((y + t * d) % P + t * h₁) % P := by
        intro t
        calc (y + t * ((h₁ + d) % P)) % P = (y + t * (h₁ + d)) % P := by
              rw [Nat.add_mod y, Nat.mul_mod t, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          _ = ((y + t * d) + t * h₁) % P := by congr 1; rw [Nat.mul_add]; omega
          _ = ((y + t * d) % P + t * h₁) % P := (add_mod_add_eq P y (t * d) (t * h₁)).symm
      rw [harg t₁, harg t₂, harg t₃]
      unfold diffFunc
      let a1 := g₁ ((y + t₁ * d) % P); let b1 := g₁ (((y + t₁ * d) % P + t₁ * h₁) % P)
      let a2 := g₂ ((y + t₂ * d) % P); let b2 := g₂ (((y + t₂ * d) % P + t₂ * h₁) % P)
      let a3 := g₃ ((y + t₃ * d) % P); let b3 := g₃ (((y + t₃ * d) % P + t₃ * h₁) % P)
      unfold QRat.eqv
      change (((a1.num * a2.num) * a3.num) * ((b1.num * b2.num) * b3.num)) *
          (((a1.den * b1.den) * ((a2.den * b2.den) * (a3.den * b3.den)) : Nat) : Int) =
        ((a1.num * b1.num) * ((a2.num * b2.num) * (a3.num * b3.num))) *
          ((((a1.den * a2.den) * a3.den) * ((b1.den * b2.den) * b3.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have e4 := rSum_eqv_congr (List.range P) fun y _ => rSum_eqv_congr (List.range P) fun d _ =>
      rSum_eqv_congr (List.range P) fun h₁ _ => e3 y d h₁
    -- Swap `(y, d, h₁) → (h₁, d, y)` and shift `z = (y + t₁ d) % P`:
    have sw1 := rSum_eqv_congr (List.range P) fun y _ => rSum_swap (List.range P) (List.range P)
      (fun d h₁ => diffFunc P (t₁ * h₁) g₁ ((y + t₁ * d) % P) *
        (diffFunc P (t₂ * h₁) g₂ ((y + t₂ * d) % P) * diffFunc P (t₃ * h₁) g₃ ((y + t₃ * d) % P)))
    have sw2 := rSum_swap (List.range P) (List.range P) (fun y h₁ => rSum (List.range P) (fun d =>
      diffFunc P (t₁ * h₁) g₁ ((y + t₁ * d) % P) *
        (diffFunc P (t₂ * h₁) g₂ ((y + t₂ * d) % P) * diffFunc P (t₃ * h₁) g₃ ((y + t₃ * d) % P))))
    have sw3 := rSum_eqv_congr (List.range P) fun h₁ _ => rSum_swap (List.range P) (List.range P)
      (fun y d => diffFunc P (t₁ * h₁) g₁ ((y + t₁ * d) % P) *
        (diffFunc P (t₂ * h₁) g₂ ((y + t₂ * d) % P) * diffFunc P (t₃ * h₁) g₃ ((y + t₃ * d) % P)))
    have shz : ∀ h₁ ∈ List.range P, ∀ d ∈ List.range P,
        rSum (List.range P) (fun y => diffFunc P (t₁ * h₁) g₁ ((y + t₁ * d) % P) *
          (diffFunc P (t₂ * h₁) g₂ ((y + t₂ * d) % P) * diffFunc P (t₃ * h₁) g₃ ((y + t₃ * d) % P))) ≈q
        rSum (List.range P) (fun z => diffFunc P (t₁ * h₁) g₁ z *
          (diffFunc P (t₂ * h₁) g₂ ((z + u₂ * d) % P) * diffFunc P (t₃ * h₁) g₃ ((z + u₃ * d) % P))) := by
      intro h₁ _ d _
      have hr := rSum_shift_range hPpos (t₁ * d) (fun z => diffFunc P (t₁ * h₁) g₁ z *
        (diffFunc P (t₂ * h₁) g₂ ((z + u₂ * d) % P) * diffFunc P (t₃ * h₁) g₃ ((z + u₃ * d) % P)))
      refine QRat.eqv_trans (rSum_eqv_congr (List.range P) fun y hy => ?_) hr
      have hrel : ∀ a : Nat, a < P → (t₁ + subMod P a s₁) % P = subMod P a s₀ := by
        intro a ha
        have h1 : addMod P ((t₁ + subMod P a s₁) % P) s₀ = addMod P (subMod P a s₀) s₀ := by
          rw [addMod_subMod_cancel hPpos ha s₀]
          change addMod P (addMod P t₁ (subMod P a s₁)) s₀ = a
          rw [addMod_comm P t₁, addMod_assoc, addMod_comm P t₁ s₀]
          have ht1 : addMod P s₀ t₁ = s₁ := by rw [addMod_comm]; exact addMod_subMod_cancel hPpos hs₁ s₀
          rw [ht1]; exact addMod_subMod_cancel hPpos ha s₁
        exact addMod_cancel_right hPpos (Nat.mod_lt _ hPpos) (subMod_lt hPpos _ _) s₀ h1
      have harg2 : ((y + t₁ * d) % P + u₂ * d) % P = (y + t₂ * d) % P := by
        calc ((y + t₁ * d) % P + u₂ * d) % P = (y + (t₁ + u₂) * d) % P := by
              rw [add_mod_add_eq, Nat.add_assoc, ← Nat.add_mul]
          _ = (y + ((t₁ + u₂) * d) % P) % P := (Nat.add_mod_mod ..).symm
          _ = (y + (((t₁ + u₂) % P) * d) % P) % P := by rw [Nat.mod_mul_mod]
          _ = (y + ((t₁ + u₂) % P) * d) % P := Nat.add_mod_mod ..
          _ = (y + t₂ * d) % P := by rw [hrel s₂ hs₂]
      have harg3 : ((y + t₁ * d) % P + u₃ * d) % P = (y + t₃ * d) % P := by
        calc ((y + t₁ * d) % P + u₃ * d) % P = (y + (t₁ + u₃) * d) % P := by
              rw [add_mod_add_eq, Nat.add_assoc, ← Nat.add_mul]
          _ = (y + ((t₁ + u₃) * d) % P) % P := (Nat.add_mod_mod ..).symm
          _ = (y + (((t₁ + u₃) % P) * d) % P) % P := by rw [Nat.mod_mul_mod]
          _ = (y + ((t₁ + u₃) % P) * d) % P := Nat.add_mod_mod ..
          _ = (y + t₃ * d) % P := by rw [hrel s₃ hs₃]
      rw [harg2, harg3]; exact QRat.eqv_refl _
    have sw4 := rSum_eqv_congr (List.range P) fun h₁ hh₁ => rSum_eqv_congr (List.range P) fun d hd => shz h₁ hh₁ d hd
    have sw5 := rSum_eqv_congr (List.range P) fun h₁ _ => rSum_swap (List.range P) (List.range P)
      (fun d z => diffFunc P (t₁ * h₁) g₁ z *
        (diffFunc P (t₂ * h₁) g₂ ((z + u₂ * d) % P) * diffFunc P (t₃ * h₁) g₃ ((z + u₃ * d) % P)))
    have sw6 := rSum_eqv_congr (List.range P) fun h₁ _ => rSum_eqv_congr (List.range P) fun z _ =>
      rSum_mul_left (List.range P) (diffFunc P (t₁ * h₁) g₁ z)
        (fun d => diffFunc P (t₂ * h₁) g₂ ((z + u₂ * d) % P) * diffFunc P (t₃ * h₁) g₃ ((z + u₃ * d) % P))
    exact QRat.eqv_trans e1 (QRat.eqv_trans e2 (QRat.eqv_trans e4 (QRat.eqv_trans sw1
      (QRat.eqv_trans sw2 (QRat.eqv_trans sw3 (QRat.eqv_trans sw4 (QRat.eqv_trans sw5 sw6)))))))
  -- Step 2: Apply CS #2 on `(h₁, z)` eliminating `Δ_{t₁ h₁} g₁(z)`.
  have hCS2 : (F * F) * (F * F) ≤ QRat.ofNat (P ^ 4) *
      rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => C₁ h₁ z * C₁ h₁ z)) := by
    have h1 := qrat_sq_le_sq (QRat.sq_nonneg F) (QRat.le_of_eqv_right hCS1 (QRat.eqv_mul_congr (QRat.eqv_refl _) hB1_eq))
    have hc2 := rSum2_mul_sq_le_of_unit P (fun h₁ z => diffFunc P (t₁ * h₁) g₁ z) C₁
      (fun h₁ _ z hz => diffFunc_unit hPpos hg₁ z hz)
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P)) hc2
    have hre1 : (QRat.ofNat P * rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => diffFunc P (t₁ * h₁) g₁ z * C₁ h₁ z))) *
        (QRat.ofNat P * rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => diffFunc P (t₁ * h₁) g₁ z * C₁ h₁ z))) ≈q
        QRat.ofNat (P * P) * (rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => diffFunc P (t₁ * h₁) g₁ z * C₁ h₁ z)) *
          rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => diffFunc P (t₁ * h₁) g₁ z * C₁ h₁ z))) := by
      unfold QRat.eqv QRat.ofNat; let S := rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => diffFunc P (t₁ * h₁) g₁ z * C₁ h₁ z))
      change (((P : Int) * S.num) * ((P : Int) * S.num)) * ((1 * (S.den * S.den) : Nat) : Int) =
        (((P * P : Nat) : Int) * (S.num * S.num)) * (((1 * S.den) * (1 * S.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hre2 : QRat.ofNat (P * P) * (QRat.ofNat (P * P) *
          rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => C₁ h₁ z * C₁ h₁ z))) ≈q
        QRat.ofNat (P ^ 4) * rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => C₁ h₁ z * C₁ h₁ z)) := by
      unfold QRat.eqv QRat.ofNat; let R := rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => C₁ h₁ z * C₁ h₁ z))
      have hp4 : P ^ 4 = (P * P) * (P * P) := by simp [Nat.pow_succ]; grind
      rw [hp4]
      change (((P * P : Nat) : Int) * (((P * P : Nat) : Int) * R.num)) * ((1 * R.den : Nat) : Int) =
        ((((P * P) * (P * P) : Nat) : Int) * R.num) * ((1 * (1 * R.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_trans (QRat.le_of_eqv_right h1 hre1) (QRat.le_of_eqv_right hmul hre2)
  -- Expand `∑_{h₁, z} (C₁ h₁ z)²` by `d' = (d + h₂) % P`, then shift `w = (z + u₂ d) % P`!
  let D₂ : Nat → Nat → Nat → QRat := fun h₁ h₂ w =>
    rSum (List.range P) (fun d => diffFunc P (u₃ * h₂) (diffFunc P (t₃ * h₁) g₃) ((w + v₃ * d) % P))
  have hC1_eq : rSum (List.range P) (fun h₁ => rSum (List.range P) (fun z => C₁ h₁ z * C₁ h₁ z)) ≈q
      rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w =>
        diffFunc P (u₂ * h₂) (diffFunc P (t₂ * h₁) g₂) w * D₂ h₁ h₂ w))) := by
    apply rSum_eqv_congr (List.range P); intro h₁ _
    let G2 := diffFunc P (t₂ * h₁) g₂
    let G3 := diffFunc P (t₃ * h₁) g₃
    have e1 := rSum_eqv_congr (List.range P) fun z _ => rSum_sq_expand (List.range P)
      (fun d => G2 ((z + u₂ * d) % P) * G3 ((z + u₃ * d) % P))
    have e2 := rSum_eqv_congr (List.range P) fun z _ => rSum_eqv_congr (List.range P) fun d _ =>
      QRat.eqv_symm (rSum_shift_range hPpos d (fun d' =>
        (G2 ((z + u₂ * d) % P) * G3 ((z + u₃ * d) % P)) *
        (G2 ((z + u₂ * d') % P) * G3 ((z + u₃ * d') % P))))
    have e3 : ∀ z d h₂ : Nat,
        (G2 ((z + u₂ * d) % P) * G3 ((z + u₃ * d) % P)) *
        (G2 ((z + u₂ * ((h₂ + d) % P)) % P) * G3 ((z + u₃ * ((h₂ + d) % P)) % P)) ≈q
        diffFunc P (u₂ * h₂) G2 ((z + u₂ * d) % P) * diffFunc P (u₃ * h₂) G3 ((z + u₃ * d) % P) := by
      intro z d h₂
      have harg : ∀ u : Nat, (z + u * ((h₂ + d) % P)) % P = ((z + u * d) % P + u * h₂) % P := by
        intro u
        calc (z + u * ((h₂ + d) % P)) % P = (z + u * (h₂ + d)) % P := by
              rw [Nat.add_mod z, Nat.mul_mod u, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          _ = ((z + u * d) + u * h₂) % P := by congr 1; rw [Nat.mul_add]; omega
          _ = ((z + u * d) % P + u * h₂) % P := (add_mod_add_eq P z (u * d) (u * h₂)).symm
      rw [harg u₂, harg u₃]
      unfold diffFunc
      let a2 := G2 ((z + u₂ * d) % P); let b2 := G2 (((z + u₂ * d) % P + u₂ * h₂) % P)
      let a3 := G3 ((z + u₃ * d) % P); let b3 := G3 (((z + u₃ * d) % P + u₃ * h₂) % P)
      unfold QRat.eqv
      change ((a2.num * a3.num) * (b2.num * b3.num)) * (((a2.den * b2.den) * (a3.den * b3.den) : Nat) : Int) =
        ((a2.num * b2.num) * (a3.num * b3.num)) * (((a2.den * a3.den) * (b2.den * b3.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have e4 := rSum_eqv_congr (List.range P) fun z _ => rSum_eqv_congr (List.range P) fun d _ =>
      rSum_eqv_congr (List.range P) fun h₂ _ => e3 z d h₂
    have sw1 := rSum_eqv_congr (List.range P) fun z _ => rSum_swap (List.range P) (List.range P)
      (fun d h₂ => diffFunc P (u₂ * h₂) G2 ((z + u₂ * d) % P) * diffFunc P (u₃ * h₂) G3 ((z + u₃ * d) % P))
    have sw2 := rSum_swap (List.range P) (List.range P) (fun z h₂ => rSum (List.range P) (fun d =>
      diffFunc P (u₂ * h₂) G2 ((z + u₂ * d) % P) * diffFunc P (u₃ * h₂) G3 ((z + u₃ * d) % P)))
    have sw3 := rSum_eqv_congr (List.range P) fun h₂ _ => rSum_swap (List.range P) (List.range P)
      (fun z d => diffFunc P (u₂ * h₂) G2 ((z + u₂ * d) % P) * diffFunc P (u₃ * h₂) G3 ((z + u₃ * d) % P))
    have shw : ∀ h₂ ∈ List.range P, ∀ d ∈ List.range P,
        rSum (List.range P) (fun z => diffFunc P (u₂ * h₂) G2 ((z + u₂ * d) % P) * diffFunc P (u₃ * h₂) G3 ((z + u₃ * d) % P)) ≈q
        rSum (List.range P) (fun w => diffFunc P (u₂ * h₂) G2 w * diffFunc P (u₃ * h₂) G3 ((w + v₃ * d) % P)) := by
      intro h₂ _ d _
      have hr := rSum_shift_range hPpos (u₂ * d)
        (fun w => diffFunc P (u₂ * h₂) G2 w * diffFunc P (u₃ * h₂) G3 ((w + v₃ * d) % P))
      refine QRat.eqv_trans (rSum_eqv_congr (List.range P) fun z _ => ?_) hr
      have hrel : (u₂ + v₃) % P = u₃ := by
        have h1 : addMod P ((u₂ + v₃) % P) s₁ = addMod P u₃ s₁ := by
          rw [addMod_subMod_cancel hPpos hs₃ s₁]
          change addMod P (addMod P u₂ v₃) s₁ = s₃
          rw [addMod_comm P u₂ v₃, addMod_assoc, addMod_comm P u₂ s₁]
          have hu2 : addMod P s₁ u₂ = s₂ := by rw [addMod_comm]; exact addMod_subMod_cancel hPpos hs₂ s₁
          rw [hu2]; exact addMod_subMod_cancel hPpos hs₃ s₂
        exact addMod_cancel_right hPpos (Nat.mod_lt _ hPpos) (subMod_lt hPpos _ _) s₁ h1
      have harg3 : ((z + u₂ * d) % P + v₃ * d) % P = (z + u₃ * d) % P := by
        calc ((z + u₂ * d) % P + v₃ * d) % P = (z + (u₂ + v₃) * d) % P := by
              rw [add_mod_add_eq, Nat.add_assoc, ← Nat.add_mul]
          _ = (z + ((u₂ + v₃) * d) % P) % P := (Nat.add_mod_mod ..).symm
          _ = (z + (((u₂ + v₃) % P) * d) % P) % P := by rw [Nat.mod_mul_mod]
          _ = (z + ((u₂ + v₃) % P) * d) % P := Nat.add_mod_mod ..
          _ = (z + u₃ * d) % P := by rw [hrel]
      rw [harg3]; exact QRat.eqv_refl _
    have sw4 := rSum_eqv_congr (List.range P) fun h₂ hh₂ => rSum_eqv_congr (List.range P) fun d hd => shw h₂ hh₂ d hd
    have sw5 := rSum_eqv_congr (List.range P) fun h₂ _ => rSum_swap (List.range P) (List.range P)
      (fun d w => diffFunc P (u₂ * h₂) G2 w * diffFunc P (u₃ * h₂) G3 ((w + v₃ * d) % P))
    have sw6 := rSum_eqv_congr (List.range P) fun h₂ _ => rSum_eqv_congr (List.range P) fun w _ =>
      rSum_mul_left (List.range P) (diffFunc P (u₂ * h₂) G2 w) (fun d => diffFunc P (u₃ * h₂) G3 ((w + v₃ * d) % P))
    exact QRat.eqv_trans e1 (QRat.eqv_trans e2 (QRat.eqv_trans e4 (QRat.eqv_trans sw1
      (QRat.eqv_trans sw2 (QRat.eqv_trans sw3 (QRat.eqv_trans sw4 (QRat.eqv_trans sw5 sw6)))))))
  -- Step 3: Apply CS #3 on `(h₁, h₂, w)` eliminating `Δ_{u₂ h₂} Δ_{t₂ h₁} g₂(w)`.
  have hCS3 : ((F * F) * (F * F)) * ((F * F) * (F * F)) ≤ QRat.ofNat (P ^ 11) *
      rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w =>
        D₂ h₁ h₂ w * D₂ h₁ h₂ w))) := by
    have h1 := qrat_sq_le_sq (QRat.sq_nonneg (F * F)) (QRat.le_of_eqv_right hCS2 (QRat.eqv_mul_congr (QRat.eqv_refl _) hC1_eq))
    have hc3 := rSum3_mul_sq_le_of_unit P (fun h₁ h₂ w => diffFunc P (u₂ * h₂) (diffFunc P (t₂ * h₁) g₂) w) D₂
      (fun h₁ _ h₂ _ w hw => diffFunc_unit hPpos (diffFunc_unit hPpos hg₂) w hw)
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P ^ 8)) hc3
    have hre1 : (QRat.ofNat (P ^ 4) * rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w =>
          diffFunc P (u₂ * h₂) (diffFunc P (t₂ * h₁) g₂) w * D₂ h₁ h₂ w)))) *
        (QRat.ofNat (P ^ 4) * rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w =>
          diffFunc P (u₂ * h₂) (diffFunc P (t₂ * h₁) g₂) w * D₂ h₁ h₂ w)))) ≈q
        QRat.ofNat (P ^ 8) * (rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w =>
          diffFunc P (u₂ * h₂) (diffFunc P (t₂ * h₁) g₂) w * D₂ h₁ h₂ w))) *
          rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w =>
            diffFunc P (u₂ * h₂) (diffFunc P (t₂ * h₁) g₂) w * D₂ h₁ h₂ w)))) := by
      unfold QRat.eqv QRat.ofNat
      let S := rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w =>
        diffFunc P (u₂ * h₂) (diffFunc P (t₂ * h₁) g₂) w * D₂ h₁ h₂ w)))
      have hp8 : P ^ 8 = P ^ 4 * P ^ 4 := by rw [← Nat.pow_add]
      rw [hp8]
      change ((((P ^ 4 : Nat) : Int) * S.num) * (((P ^ 4 : Nat) : Int) * S.num)) * ((1 * (S.den * S.den) : Nat) : Int) =
        (((P ^ 4 * P ^ 4 : Nat) : Int) * (S.num * S.num)) * (((1 * S.den) * (1 * S.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hre2 : QRat.ofNat (P ^ 8) * (QRat.ofNat (P * P * P) *
          rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w => D₂ h₁ h₂ w * D₂ h₁ h₂ w)))) ≈q
        QRat.ofNat (P ^ 11) *
          rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w => D₂ h₁ h₂ w * D₂ h₁ h₂ w))) := by
      unfold QRat.eqv QRat.ofNat
      let R := rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w => D₂ h₁ h₂ w * D₂ h₁ h₂ w)))
      have hp11 : P ^ 11 = P ^ 8 * (P * P * P) := by
        have h3 : P * P * P = P ^ 3 := by simp [Nat.pow_succ]
        rw [h3, ← Nat.pow_add]
      rw [hp11]
      change (((P ^ 8 : Nat) : Int) * (((P * P * P : Nat) : Int) * R.num)) * ((1 * R.den : Nat) : Int) =
        (((P ^ 8 * (P * P * P) : Nat) : Int) * R.num) * ((1 * (1 * R.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_trans (QRat.le_of_eqv_right h1 hre1) (QRat.le_of_eqv_right hmul hre2)
  -- Step 4: Evaluate `∑_{h₁, h₂, w} (D₂ h₁ h₂ w)² = P * U3Raw P g₃` via prime scalings `t₃, u₃, v₃`!
  have hD2_eq : rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun w =>
      D₂ h₁ h₂ w * D₂ h₁ h₂ w))) ≈q QRat.ofNat P * U3Raw P g₃ := by
    have hinner : ∀ h₁ h₂ : Nat,
        rSum (List.range P) (fun w => D₂ h₁ h₂ w * D₂ h₁ h₂ w) ≈q
        QRat.ofNat P * rSum (List.range P) (fun x => rSum (List.range P) (fun h₃ =>
          diffFunc P (t₃ * h₁) g₃ x * diffFunc P (t₃ * h₁) g₃ ((x + u₃ * h₂) % P) *
          diffFunc P (t₃ * h₁) g₃ ((x + v₃ * h₃) % P) * diffFunc P (t₃ * h₁) g₃ ((x + u₃ * h₂ + v₃ * h₃) % P))) := by
      intro h₁ h₂
      let H3 := diffFunc P (t₃ * h₁) g₃
      let J3 := diffFunc P (u₃ * h₂) H3
      have e1 := rSum_eqv_congr (List.range P) fun w _ => rSum_sq_expand (List.range P) (fun d => J3 ((w + v₃ * d) % P))
      have e2 := rSum_eqv_congr (List.range P) fun w _ => rSum_eqv_congr (List.range P) fun d _ =>
        QRat.eqv_symm (rSum_shift_range hPpos d (fun d' => J3 ((w + v₃ * d) % P) * J3 ((w + v₃ * d') % P)))
      have sw1 := rSum_swap (List.range P) (List.range P) (fun w d =>
        rSum (List.range P) (fun h₃ => J3 ((w + v₃ * d) % P) * J3 ((w + v₃ * ((h₃ + d) % P)) % P)))
      have shx : ∀ d ∈ List.range P,
          rSum (List.range P) (fun w => rSum (List.range P) (fun h₃ => J3 ((w + v₃ * d) % P) * J3 ((w + v₃ * ((h₃ + d) % P)) % P))) ≈q
          rSum (List.range P) (fun x => rSum (List.range P) (fun h₃ =>
            H3 x * H3 ((x + u₃ * h₂) % P) * H3 ((x + v₃ * h₃) % P) * H3 ((x + u₃ * h₂ + v₃ * h₃) % P))) := by
        intro d _
        have hr := rSum_shift_range hPpos (v₃ * d) (fun x => rSum (List.range P) (fun h₃ =>
          H3 x * H3 ((x + u₃ * h₂) % P) * H3 ((x + v₃ * h₃) % P) * H3 ((x + u₃ * h₂ + v₃ * h₃) % P)))
        refine QRat.eqv_trans (rSum_eqv_congr (List.range P) fun w _ => rSum_eqv_congr (List.range P) fun h₃ _ => ?_) hr
        have harg : (w + v₃ * ((h₃ + d) % P)) % P = ((w + v₃ * d) % P + v₃ * h₃) % P := by
          calc (w + v₃ * ((h₃ + d) % P)) % P = (w + v₃ * (h₃ + d)) % P := by
                rw [Nat.add_mod w, Nat.mul_mod v₃, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
            _ = ((w + v₃ * d) + v₃ * h₃) % P := by congr 1; rw [Nat.mul_add]; omega
            _ = ((w + v₃ * d) % P + v₃ * h₃) % P := (add_mod_add_eq P w (v₃ * d) (v₃ * h₃)).symm
        have harg2 : (((w + v₃ * d) % P + v₃ * h₃) % P + u₃ * h₂) % P = ((w + v₃ * d) % P + u₃ * h₂ + v₃ * h₃) % P := by
          rw [add_mod_add_eq]; congr 1; omega
        rw [harg]; dsimp only [J3, diffFunc]; rw [harg2]
        exact QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _)
      have e3 := rSum_eqv_congr (List.range P) shx
      have e4 := rSum_const (List.range P) (rSum (List.range P) (fun x => rSum (List.range P) (fun h₃ =>
        H3 x * H3 ((x + u₃ * h₂) % P) * H3 ((x + v₃ * h₃) % P) * H3 ((x + u₃ * h₂ + v₃ * h₃) % P))))
      rw [List.length_range] at e4
      exact QRat.eqv_trans e1 (QRat.eqv_trans e2 (QRat.eqv_trans sw1 (QRat.eqv_trans e3 e4)))
    have step1 := rSum_eqv_congr (List.range P) fun h₁ _ => rSum_eqv_congr (List.range P) fun h₂ _ => hinner h₁ h₂
    have pull1 := rSum_eqv_congr (List.range P) fun h₁ _ => rSum_mul_left (List.range P) (QRat.ofNat P)
      (fun h₂ => rSum (List.range P) (fun x => rSum (List.range P) (fun h₃ =>
        diffFunc P (t₃ * h₁) g₃ x * diffFunc P (t₃ * h₁) g₃ ((x + u₃ * h₂) % P) *
        diffFunc P (t₃ * h₁) g₃ ((x + v₃ * h₃) % P) * diffFunc P (t₃ * h₁) g₃ ((x + u₃ * h₂ + v₃ * h₃) % P))))
    have pull2 := rSum_mul_left (List.range P) (QRat.ofNat P) (fun h₁ => rSum (List.range P) (fun h₂ =>
      rSum (List.range P) (fun x => rSum (List.range P) (fun h₃ =>
        diffFunc P (t₃ * h₁) g₃ x * diffFunc P (t₃ * h₁) g₃ ((x + u₃ * h₂) % P) *
        diffFunc P (t₃ * h₁) g₃ ((x + v₃ * h₃) % P) * diffFunc P (t₃ * h₁) g₃ ((x + u₃ * h₂ + v₃ * h₃) % P)))))
    -- Now reindex `h₁ ↦ (t₃ * h₁) % P`, `h₂ ↦ (u₃ * h₂) % P`, `h₃ ↦ (v₃ * h₃) % P`!
    have hre_inner : ∀ h : Nat,
        rSum (List.range P) (fun h₂ => rSum (List.range P) (fun x => rSum (List.range P) (fun h₃ =>
          diffFunc P h g₃ x * diffFunc P h g₃ ((x + u₃ * h₂) % P) *
          diffFunc P h g₃ ((x + v₃ * h₃) % P) * diffFunc P h g₃ ((x + u₃ * h₂ + v₃ * h₃) % P)))) ≈q
        U2Raw P (diffFunc P h g₃) := by
      intro h
      let H := diffFunc P h g₃
      have hsc3 : ∀ h₂ x : Nat,
          rSum (List.range P) (fun h₃ => H x * H ((x + u₃ * h₂) % P) * H ((x + v₃ * h₃) % P) * H ((x + u₃ * h₂ + v₃ * h₃) % P)) ≈q
          rSum (List.range P) (fun b => H x * H ((x + u₃ * h₂) % P) * H ((x + b) % P) * H ((x + u₃ * h₂ + b) % P)) := by
        intro h₂ x
        have hs := rSum_scale_range hP hv₃_pos.1 hv₃_pos.2
          (fun b => H x * H ((x + u₃ * h₂) % P) * H ((x + b) % P) * H ((x + u₃ * h₂ + b) % P))
        refine QRat.eqv_trans (rSum_eqv_congr (List.range P) fun h₃ _ => ?_) hs
        have h1 : (x + (v₃ * h₃) % P) % P = (x + v₃ * h₃) % P := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : (x + u₃ * h₂ + (v₃ * h₃) % P) % P = (x + u₃ * h₂ + v₃ * h₃) % P := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, h2]; exact QRat.eqv_refl _
      have s1 := rSum_eqv_congr (List.range P) fun h₂ _ => rSum_eqv_congr (List.range P) fun x _ => hsc3 h₂ x
      have s2 := rSum_swap (List.range P) (List.range P) (fun h₂ x =>
        rSum (List.range P) (fun b => H x * H ((x + u₃ * h₂) % P) * H ((x + b) % P) * H ((x + u₃ * h₂ + b) % P)))
      have s3 : rSum (List.range P) (fun x => rSum (List.range P) (fun h₂ =>
          rSum (List.range P) (fun b => H x * H ((x + u₃ * h₂) % P) * H ((x + b) % P) * H ((x + u₃ * h₂ + b) % P)))) ≈q
          U2Raw P H := by
        apply rSum_eqv_congr (List.range P); intro x _
        have hs := rSum_scale_range hP hu₃_pos.1 hu₃_pos.2
          (fun a => rSum (List.range P) (fun b => H x * H ((x + a) % P) * H ((x + b) % P) * H ((x + a + b) % P)))
        refine QRat.eqv_trans (rSum_eqv_congr (List.range P) fun h₂ _ => rSum_eqv_congr (List.range P) fun b _ => ?_) hs
        have h1 : (x + (u₃ * h₂) % P) % P = (x + u₃ * h₂) % P := by rw [Nat.add_mod_mod]
        have h2 : (x + (u₃ * h₂) % P + b) % P = (x + u₃ * h₂ + b) % P := by
          calc (x + (u₃ * h₂) % P + b) % P = ((x + (u₃ * h₂) % P) % P + b) % P := (Nat.mod_add_mod ..).symm
            _ = ((x + u₃ * h₂) % P + b) % P := by rw [h1]
            _ = (x + u₃ * h₂ + b) % P := Nat.mod_add_mod ..
        rw [h1, h2]; exact QRat.eqv_refl _
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
    have s_h1 : rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ => rSum (List.range P) (fun x => rSum (List.range P) (fun h₃ =>
          diffFunc P (t₃ * h₁) g₃ x * diffFunc P (t₃ * h₁) g₃ ((x + u₃ * h₂) % P) *
          diffFunc P (t₃ * h₁) g₃ ((x + v₃ * h₃) % P) * diffFunc P (t₃ * h₁) g₃ ((x + u₃ * h₂ + v₃ * h₃) % P))))) ≈q
        U3Raw P g₃ := by
      have t1 := rSum_eqv_congr (List.range P) fun h₁ _ => hre_inner (t₃ * h₁)
      have t2 : rSum (List.range P) (fun h₁ => U2Raw P (diffFunc P (t₃ * h₁) g₃)) ≈q
          rSum (List.range P) (fun h₁ => U2Raw P (diffFunc P ((t₃ * h₁) % P) g₃)) := by
        apply rSum_eqv_congr (List.range P); intro h₁ _
        apply rSum_eqv_congr (List.range P); intro x _
        apply rSum_eqv_congr (List.range P); intro a _
        apply rSum_eqv_congr (List.range P); intro b _
        have hd : ∀ u : Nat, diffFunc P (t₃ * h₁) g₃ u = diffFunc P ((t₃ * h₁) % P) g₃ u := by
          intro u; unfold diffFunc; rw [Nat.add_mod_mod]
        rw [hd, hd, hd, hd]; exact QRat.eqv_refl _
      exact QRat.eqv_trans t1 (QRat.eqv_trans t2 (rSum_scale_range hP ht₃_pos.1 ht₃_pos.2 (fun h => U2Raw P (diffFunc P h g₃))))
    exact QRat.eqv_trans step1 (QRat.eqv_trans pull1 (QRat.eqv_trans pull2 (QRat.eqv_mul_congr (QRat.eqv_refl _) s_h1)))
  have hfin := QRat.le_of_eqv_right hCS3 (QRat.eqv_mul_congr (QRat.eqv_refl _) hD2_eq)
  have hre12 : QRat.ofNat (P ^ 11) * (QRat.ofNat P * U3Raw P g₃) ≈q QRat.ofNat (P ^ 12) * U3Raw P g₃ := by
    unfold QRat.eqv QRat.ofNat; let U := U3Raw P g₃
    have hp12 : P ^ 12 = P ^ 11 * P := by rw [Nat.pow_succ]
    rw [hp12]
    change (((P ^ 11 : Nat) : Int) * ((P : Int) * U.num)) * ((1 * U.den : Nat) : Int) =
      (((P ^ 11 * P : Nat) : Int) * U.num) * ((1 * (1 * U.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_right hfin hre12

/-! ### Section 3: Balanced Function Telescoping for 4-AP-Free `A ⊆ [0, N)` -/

/-- Exact 4-AP-free → large `U³` theorem (`four_ap_free_large_u3`):
    If `32 ≤ N`, `isFourAPFreeZ N A`, `0 < A.length`, `D = N / A.length + 1`, `64 * D^4 ≤ N`,
    and `P` is a prime with `4 * N < P ≤ 8 * N`, then for the balanced function
    `f(x) = 1_A(x) - (|A| / N) · 1_{[0, N)}(x)`:
    `P⁴ ≤ (2¹¹² · D³²) · U3Raw P f`! -/
theorem four_ap_free_large_u3 {N P : Nat} {A : List Nat}
    (hN32 : 32 ≤ N) (hA : isFourAPFreeZ N A) (hApos : 0 < A.length)
    (hP_prime : IsPrimeNat P) (hP_gt : 4 * N < P) (hP_le : P ≤ 8 * N)
    (hN_large : 64 * (N / A.length + 1) ^ 4 ≤ N) :
    let D := N / A.length + 1
    let α := QRat.mkPos (A.length : Int) N (by omega)
    let f : Nat → QRat := fun x => (if x ∈ A then QRat.one else QRat.zero) - α * (if x < N then QRat.one else QRat.zero)
    (∀ x, x < P → qAbs (f x) ≤ QRat.one) ∧
    (∀ x, N ≤ x → x < P → f x ≈q QRat.zero) ∧
    (rSum (List.range P) f ≈q QRat.zero) ∧
    QRat.ofNat (P * P * P * P) ≤ QRat.ofNat (2 ^ 112 * D ^ 32) * U3Raw P f := by
  dsimp only
  let D := N / A.length + 1
  let α := QRat.mkPos (A.length : Int) N (by omega)
  let indA : Nat → QRat := fun x => if x ∈ A then QRat.one else QRat.zero
  let indI : Nat → QRat := fun x => if x < N then QRat.one else QRat.zero
  let αI : Nat → QRat := fun x => α * indI x
  let f : Nat → QRat := fun x => indA x - αI x
  have hAleN : A.length ≤ N := by
    have h := length_le_of_inj_into (l₁ := A) (l₂ := List.range N) id hA.1
      (fun a ha => List.mem_range.mpr (hA.2.1 a ha)) (fun _ _ _ _ h => h)
    rwa [List.length_range] at h
  have hα_nn : QRat.zero ≤ α := by
    unfold α QRat.mkPos QRat.zero; change (0 : Int) * (N : Int) ≤ (A.length : Int) * 1; simp
  have hα_le1 : α ≤ QRat.one := by
    unfold α QRat.mkPos QRat.one; change (A.length : Int) * 1 ≤ 1 * (N : Int); omega
  have hD_pos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hN_le_DA : N ≤ D * A.length := by
    dsimp only [D]
    have hd := Nat.div_add_mod N A.length
    have hm := Nat.mod_lt N hApos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / A.length) A.length]
    grind
  have hα_lb : QRat.one ≤ QRat.ofNat D * α := by
    unfold α QRat.mkPos QRat.ofNat QRat.one
    change 1 * ((1 * N : Nat) : Int) ≤ ((D : Int) * (A.length : Int)) * 1
    simp only [Int.natCast_mul, Int.natCast_one]
    have h := Int.ofNat_le.mpr hN_le_DA
    simp only [Int.natCast_mul] at h; omega
  have hf_bd : ∀ x, x < P → qAbs (f x) ≤ QRat.one := by
    intro x _
    apply qAbs_le_iff.mpr
    dsimp only [f, indA, αI, indI]
    by_cases hxa : x ∈ A
    · have hxn : x < N := hA.2.1 x hxa
      simp only [hxa, hxn, ite_true]
      have h1 : α * QRat.one ≈q α := QRat.mul_one_eqv α
      constructor
      · have h0 : QRat.zero ≤ QRat.one - α := by
          unfold α QRat.mkPos QRat.one QRat.zero
          change (0 : Int) * ((1 * N : Nat) : Int) ≤ (1 * (N : Int) - (A.length : Int) * 1) * 1; omega
        exact QRat.le_of_eqv_right (QRat.le_trans (by decide : -QRat.one ≤ QRat.zero) h0)
          (QRat.eqv_sub_congr (QRat.eqv_refl _) (QRat.eqv_symm h1))
      · have h2 : QRat.one - α ≤ QRat.one := by
          unfold α QRat.mkPos QRat.one
          change (1 * (N : Int) - (A.length : Int) * 1) * 1 ≤ 1 * ((1 * N : Nat) : Int); omega
        exact QRat.le_of_eqv_left (QRat.eqv_sub_congr (QRat.eqv_refl _) h1) h2
    · by_cases hxn : x < N
      · simp only [hxa, hxn, ite_true, ite_false]
        have h1 : QRat.zero - α * QRat.one ≈q -α := by
          unfold α QRat.mkPos QRat.zero QRat.one QRat.eqv
          change (0 * ((N * 1 : Nat) : Int) - ((A.length : Int) * 1) * 1) * (N : Int) =
            (-(A.length : Int)) * ((1 * (N * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        constructor
        · have : -QRat.one ≤ -α := by
            unfold α QRat.mkPos QRat.one; change (-1 : Int) * (N : Int) ≤ (-(A.length : Int)) * 1; omega
          exact QRat.le_of_eqv_right this (QRat.eqv_symm h1)
        · have : -α ≤ QRat.one := by
            unfold α QRat.mkPos QRat.one; change (-(A.length : Int)) * 1 ≤ 1 * (N : Int); omega
          exact QRat.le_of_eqv_left h1 this
      · simp only [hxa, hxn, ite_false]
        have hz : QRat.zero - α * QRat.zero ≈q QRat.zero := by
          unfold α QRat.mkPos QRat.zero QRat.eqv
          change (0 * ((N * 1 : Nat) : Int) - ((A.length : Int) * 0) * 1) * 1 = 0 * ((1 * (N * 1) : Nat) : Int); grind
        exact ⟨QRat.le_of_eqv_right (by decide) (QRat.eqv_symm hz), QRat.le_of_eqv_left hz (by decide)⟩
  have hf_ext : ∀ x, N ≤ x → x < P → f x ≈q QRat.zero := by
    intro x hxN _
    have hna : x ∉ A := fun hm => by have := hA.2.1 x hm; omega
    have hni : ¬ x < N := by omega
    dsimp only [f, indA, αI, indI]; simp only [hna, hni, ite_false]
    unfold α QRat.mkPos QRat.zero QRat.eqv
    change (0 * ((N * 1 : Nat) : Int) - ((A.length : Int) * 0) * 1) * 1 = 0 * ((1 * (N * 1) : Nat) : Int); grind
  have hf_mean : rSum (List.range P) f ≈q QRat.zero := by
    have h1 := rSum_sub (List.range P) indA αI
    have hA_sum : rSum (List.range P) indA ≈q QRat.ofNat A.length := by
      have hgen : ∀ l : List Nat, rSum l indA ≈q QRat.ofNat (l.filter (fun x => decide (x ∈ A))).length := by
        intro l; induction l with
        | nil => simp [rSum, QRat.ofNat]; decide
        | cons x xs ih =>
          simp only [rSum, List.filter_cons, indA]
          by_cases hm : x ∈ A
          · simp only [hm, decide_true, ite_true, List.length_cons]
            have hadd := QRat.eqv_add_congr (QRat.eqv_refl QRat.one) ih
            have hstep : QRat.one + QRat.ofNat (xs.filter (fun y => decide (y ∈ A))).length ≈q
                QRat.ofNat ((xs.filter (fun y => decide (y ∈ A))).length + 1) := by
              unfold QRat.eqv QRat.one QRat.ofNat
              change (1 * 1 + ((xs.filter (fun y => decide (y ∈ A))).length : Int) * 1) * 1 =
                ((((xs.filter (fun y => decide (y ∈ A))).length + 1 : Nat) : Int)) * ((1 * 1 : Nat) : Int)
              simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]; grind
            exact QRat.eqv_trans hadd hstep
          · simp only [hm, decide_false, ite_false]
            exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl QRat.zero) ih) (QRat.zero_add_eqv _)
      have hlen : ((List.range P).filter (fun x => decide (x ∈ A))).length = A.length := by
        have hle1 := length_le_of_inj_into (l₁ := (List.range P).filter (fun x => decide (x ∈ A))) (l₂ := A)
          id (List.Pairwise.filter _ List.nodup_range)
          (fun x hx => by simpa using (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
        have hle2 := length_le_of_inj_into (l₁ := A) (l₂ := (List.range P).filter (fun x => decide (x ∈ A)))
          id hA.1 (fun x hx => by
            rw [List.mem_filter, List.mem_range]
            have hlt := hA.2.1 x hx; exact ⟨Nat.lt_trans hlt (by omega : N < P), by simpa using hx⟩) (fun _ _ _ _ h => h)
        omega
      rw [← hlen]; exact hgen (List.range P)
    have hI_sum : rSum (List.range P) αI ≈q QRat.ofNat A.length := by
      have hpull := rSum_mul_left (List.range P) α indI
      have hcnt : rSum (List.range P) indI ≈q QRat.ofNat N := by
        have hgen : ∀ l : List Nat, rSum l indI ≈q QRat.ofNat (l.filter (fun x => decide (x < N))).length := by
          intro l; induction l with
          | nil => simp [rSum, QRat.ofNat]; decide
          | cons x xs ih =>
            simp only [rSum, List.filter_cons, indI]
            by_cases hm : x < N
            · simp only [hm, decide_true, ite_true, List.length_cons]
              have hadd := QRat.eqv_add_congr (QRat.eqv_refl QRat.one) ih
              have hstep : QRat.one + QRat.ofNat (xs.filter (fun y => decide (y < N))).length ≈q
                  QRat.ofNat ((xs.filter (fun y => decide (y < N))).length + 1) := by
                unfold QRat.eqv QRat.one QRat.ofNat
                change (1 * 1 + ((xs.filter (fun y => decide (y < N))).length : Int) * 1) * 1 =
                  ((((xs.filter (fun y => decide (y < N))).length + 1 : Nat) : Int)) * ((1 * 1 : Nat) : Int)
                simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]; grind
              exact QRat.eqv_trans hadd hstep
            · simp only [hm, decide_false, ite_false]
              exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl QRat.zero) ih) (QRat.zero_add_eqv _)
        have hlen : ((List.range P).filter (fun x => decide (x < N))).length = N := by
          have hle1 := length_le_of_inj_into (l₁ := (List.range P).filter (fun x => decide (x < N))) (l₂ := List.range N)
            id (List.Pairwise.filter _ List.nodup_range)
            (fun x hx => List.mem_range.mpr (by simpa using (List.mem_filter.mp hx).2)) (fun _ _ _ _ h => h)
          have hle2 := length_le_of_inj_into (l₁ := List.range N) (l₂ := (List.range P).filter (fun x => decide (x < N)))
            id List.nodup_range (fun x hx => by
              rw [List.mem_filter, List.mem_range]
              have hlt := List.mem_range.mp hx; exact ⟨Nat.lt_trans hlt (by omega : N < P), by simpa using hlt⟩) (fun _ _ _ _ h => h)
          rw [List.length_range] at hle1 hle2; omega
        rw [← hlen]; exact hgen (List.range P)
      have hmul := QRat.eqv_mul_congr (QRat.eqv_refl α) hcnt
      have hcan : α * QRat.ofNat N ≈q QRat.ofNat A.length := by
        unfold α QRat.mkPos QRat.ofNat QRat.eqv
        change ((A.length : Int) * (N : Int)) * 1 = (A.length : Int) * ((N * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans hpull (QRat.eqv_trans hmul hcan)
    exact QRat.eqv_trans h1 (QRat.eqv_trans (QRat.eqv_sub_congr hA_sum hI_sum) (QRat.sub_self_eqv _))
  refine ⟨hf_bd, hf_ext, hf_mean, ?_⟩
  -- Now prove the `U³` lower bound!
  -- 1. Unwrapped 4-AP count on `indA`: `slopeForm P 0 1 2 3 indA indA indA indA ≤ QRat.ofNat A.length`.
  have hcountA : slopeForm P 0 1 2 3 indA indA indA indA ≤ QRat.ofNat A.length := by
    have hterm : ∀ x ∈ List.range P,
        rSum (List.range P) (fun d => indA ((x + 0 * d) % P) * indA ((x + 1 * d) % P) *
          indA ((x + 2 * d) % P) * indA ((x + 3 * d) % P)) ≤ indA x := by
      intro x hx
      have hxlt := List.mem_range.mp hx
      have honly0 : ∀ d ∈ List.range P,
          indA ((x + 0 * d) % P) * indA ((x + 1 * d) % P) *
          indA ((x + 2 * d) % P) * indA ((x + 3 * d) % P) ≤ if d = 0 then indA x else QRat.zero := by
        intro d hd
        have hdlt := List.mem_range.mp hd
        by_cases hd0 : d = 0
        · subst hd0
          simp only [ite_true, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hxlt]
          dsimp only [indA]; by_cases hxa : x ∈ A <;> simp [hxa] <;> decide
        · simp only [hd0, ite_false, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mod_eq_of_lt hxlt]
          -- Show at least one of the 4 points is NOT in `A`!
          have hnotall : ¬ (x ∈ A ∧ (x + d) % P ∈ A ∧ (x + 2 * d) % P ∈ A ∧ (x + 3 * d) % P ∈ A) := by
            rintro ⟨h0, h1, h2, h3⟩
            have hxN := hA.2.1 x h0
            by_cases hdN : d < N
            · have e1 : (x + d) % P = x + d := Nat.mod_eq_of_lt (by omega)
              have e2 : (x + 2 * d) % P = x + 2 * d := Nat.mod_eq_of_lt (by omega)
              have e3 : (x + 3 * d) % P = x + 3 * d := Nat.mod_eq_of_lt (by omega)
              rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
              exact hA.2.2 x d (by omega) h0 h1 h2 h3
            · by_cases hdhi : P - N < d
              · let d' := P - d
                let y := (x + 3 * d) % P
                have hyN : y < N := hA.2.1 y h3
                have hd'1 : 1 ≤ d' := by omega
                have hd'N : d' < N := by omega
                have hy1 : y + d' = (x + 2 * d) % P := by
                  have hmod : (y + d') % P = (x + 2 * d) % P := by
                    dsimp only [y, d']
                    have hadd : x + 3 * d + (P - d) = x + 2 * d + P := by omega
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hadd, Nat.add_mod_right]
                  rw [← Nat.mod_eq_of_lt (by omega : y + d' < P)]; exact hmod
                have hy2 : y + 2 * d' = (x + d) % P := by
                  have hmod : (y + 2 * d') % P = (x + d) % P := by
                    dsimp only [y, d']
                    have hadd : x + 3 * d + 2 * (P - d) = x + d + 2 * P := by omega
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hadd, Nat.add_mul_mod_self_right]
                  rw [← Nat.mod_eq_of_lt (by omega : y + 2 * d' < P)]; exact hmod
                have hy3 : y + 3 * d' = x := by
                  have hmod : (y + 3 * d') % P = x % P := by
                    dsimp only [y, d']
                    have hadd : x + 3 * d + 3 * (P - d) = x + 3 * P := by omega
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hadd, Nat.add_mul_mod_self_right]
                  rw [← Nat.mod_eq_of_lt (by omega : y + 3 * d' < P), hmod, Nat.mod_eq_of_lt (by omega : x < P)]
                rw [← hy1] at h2; rw [← hy2] at h1; rw [← hy3] at h0
                exact hA.2.2 y d' hd'1 h3 h2 h1 h0
              · -- `N ≤ d ≤ P - N`, so `N ≤ x + d < P`, contradicting `(x + d) % P ∈ A`!
                have hxd : (x + d) % P = x + d := Nat.mod_eq_of_lt (by omega)
                rw [hxd] at h1; have := hA.2.1 (x + d) h1; omega
          by_cases h0 : x ∈ A
          · by_cases h1 : (x + d) % P ∈ A
            · by_cases h2 : (x + 2 * d) % P ∈ A
              · have h3 : (x + 3 * d) % P ∉ A := fun hm => hnotall ⟨h0, h1, h2, hm⟩
                dsimp only [indA]; simp only [h0, h1, h2, h3, ite_true, ite_false]; decide
              · dsimp only [indA]; simp only [h0, h1, h2, ite_true, ite_false]
                by_cases h3 : (x + 3 * d) % P ∈ A <;> simp [h3] <;> decide
            · dsimp only [indA]; simp only [h0, h1, ite_true, ite_false]
              by_cases h2 : (x + 2 * d) % P ∈ A <;> by_cases h3 : (x + 3 * d) % P ∈ A <;> simp [h2, h3] <;> decide
          · dsimp only [indA]; simp only [h0, ite_false]
            by_cases h1 : (x + d) % P ∈ A <;> by_cases h2 : (x + 2 * d) % P ∈ A <;> by_cases h3 : (x + 3 * d) % P ∈ A <;> simp [h1, h2, h3] <;> decide
      have hsum := rSum_le_rSum (List.range P) honly0
      have hdelta : rSum (List.range P) (fun d => if d = 0 then indA x else QRat.zero) ≈q indA x := by
        cases hPeq : P with
        | zero => omega
        | succ P' =>
          have hrange_succ0 : ∀ k : Nat, List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
            intro k; induction k with
            | zero => rfl
            | succ m ih =>
              calc List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
                _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
                _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
                _ = 0 :: (List.range (m + 1)).map (· + 1) := by
                  rw [List.range_succ, List.map_append]; simp
          rw [hrange_succ0 P']; simp only [rSum, ite_true]
          have htail : rSum ((List.range P').map (· + 1)) (fun d => if d = 0 then indA x else QRat.zero) ≈q QRat.zero := by
            have h0 : ∀ z ∈ (List.range P').map (· + 1), (if z = 0 then indA x else QRat.zero) ≈q QRat.zero := by
              intro z hz; rw [List.mem_map] at hz; obtain ⟨u, _, rfl⟩ := hz; simp; exact QRat.eqv_refl _
            have h1 := rSum_eqv_congr _ h0
            have h2 := rSum_const ((List.range P').map (· + 1)) QRat.zero
            have h3 : QRat.ofNat ((List.range P').map (· + 1)).length * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.ofNat QRat.zero; change (((((List.range P').map (· + 1)).length) : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
            exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) htail) (QRat.add_zero_eqv _)
      exact QRat.le_of_eqv_right hsum hdelta
    have hsum := rSum_le_rSum (List.range P) hterm
    have hA_sum : rSum (List.range P) indA ≈q QRat.ofNat A.length := by
      -- Same counting argument as above.
      have hgen : ∀ l : List Nat, rSum l indA ≈q QRat.ofNat (l.filter (fun x => decide (x ∈ A))).length := by
        intro l; induction l with
        | nil => simp [rSum, QRat.ofNat]; decide
        | cons x xs ih =>
          simp only [rSum, List.filter_cons, indA]
          by_cases hm : x ∈ A
          · simp only [hm, decide_true, ite_true, List.length_cons]
            have hadd := QRat.eqv_add_congr (QRat.eqv_refl QRat.one) ih
            have hstep : QRat.one + QRat.ofNat (xs.filter (fun y => decide (y ∈ A))).length ≈q
                QRat.ofNat ((xs.filter (fun y => decide (y ∈ A))).length + 1) := by
              unfold QRat.eqv QRat.one QRat.ofNat
              change (1 * 1 + ((xs.filter (fun y => decide (y ∈ A))).length : Int) * 1) * 1 =
                ((((xs.filter (fun y => decide (y ∈ A))).length + 1 : Nat) : Int)) * ((1 * 1 : Nat) : Int)
              simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]; grind
            exact QRat.eqv_trans hadd hstep
          · simp only [hm, decide_false, ite_false]
            exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl QRat.zero) ih) (QRat.zero_add_eqv _)
      have hlen : ((List.range P).filter (fun x => decide (x ∈ A))).length = A.length := by
        have hle1 := length_le_of_inj_into (l₁ := (List.range P).filter (fun x => decide (x ∈ A))) (l₂ := A)
          id (List.Pairwise.filter _ List.nodup_range)
          (fun x hx => by simpa using (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
        have hle2 := length_le_of_inj_into (l₁ := A) (l₂ := (List.range P).filter (fun x => decide (x ∈ A)))
          id hA.1 (fun x hx => by
            rw [List.mem_filter, List.mem_range]
            have hlt := hA.2.1 x hx; exact ⟨Nat.lt_trans hlt (by omega : N < P), by simpa using hx⟩) (fun _ _ _ _ h => h)
        omega
      rw [← hlen]; exact hgen (List.range P)
    exact QRat.le_of_eqv_right hsum hA_sum
  -- 2. Lower bound on `slopeForm P 0 1 2 3 αI αI αI αI`: `≥ N² / (32 D⁴)`.
  have hcountI : QRat.ofNat (N * N) ≤ QRat.ofNat (32 * D ^ 4) * slopeForm P 0 1 2 3 αI αI αI αI := by
    let α4 := (α * α) * (α * α)
    have hα4_nn : QRat.zero ≤ α4 := QRat.sq_nonneg (α * α)
    have hterm_ge : ∀ x ∈ List.range P, ∀ d ∈ List.range P,
        (if x < N / 4 ∧ d < N / 4 then α4 else QRat.zero) ≤
        αI ((x + 0 * d) % P) * αI ((x + 1 * d) % P) * αI ((x + 2 * d) % P) * αI ((x + 3 * d) % P) := by
      intro x _ d _
      by_cases hxd : x < N / 4 ∧ d < N / 4
      · simp only [hxd]
        have e0 : (x + 0 * d) % P = x := by rw [Nat.zero_mul, Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
        have e1 : (x + 1 * d) % P = x + d := by rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
        have e2 : (x + 2 * d) % P = x + 2 * d := Nat.mod_eq_of_lt (by omega)
        have e3 : (x + 3 * d) % P = x + 3 * d := Nat.mod_eq_of_lt (by omega)
        rw [e0, e1, e2, e3]; dsimp only [αI, indI]
        have l0 : x < N := by omega
        have l1 : x + d < N := by omega
        have l2 : x + 2 * d < N := by omega
        have l3 : x + 3 * d < N := by omega
        simp only [l0, l1, l2, l3, ite_true]
        have heq : α4 ≈q ((α * QRat.one) * (α * QRat.one)) * (α * QRat.one) * (α * QRat.one) := by
          have m1 := QRat.eqv_symm (QRat.mul_one_eqv α)
          have h := QRat.eqv_mul_congr (QRat.eqv_mul_congr m1 m1) (QRat.eqv_mul_congr m1 m1)
          exact QRat.eqv_trans h (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
        exact QRat.le_of_eqv_right (QRat.le_refl _) heq
      · simp only [hxd, ite_false]
        have hnn : ∀ u : Nat, QRat.zero ≤ αI u := fun u => by
          dsimp only [αI, indI]; by_cases hu : u < N <;> simp only [hu, ite_true, ite_false]
          · exact QRat.le_of_eqv_right hα_nn (QRat.eqv_symm (QRat.mul_one_eqv α))
          · exact QRat.le_of_eqv_right (QRat.le_refl QRat.zero) (by
              unfold QRat.eqv QRat.zero; change 0 * ((α.den * 1 : Nat) : Int) = (α.num * 0) * 1; grind)
        have hmul_nn : ∀ u v : QRat, QRat.zero ≤ u → QRat.zero ≤ v → QRat.zero ≤ u * v := by
          intro u v hu hv
          change (0 : Int) * (u.den : Int) ≤ u.num * 1 at hu
          change (0 : Int) * (v.den : Int) ≤ v.num * 1 at hv
          change (0 : Int) * ((u.den * v.den : Nat) : Int) ≤ (u.num * v.num) * 1
          have := Int.mul_nonneg (by omega : 0 ≤ u.num) (by omega : 0 ≤ v.num); omega
        exact hmul_nn _ _ (hmul_nn _ _ (hmul_nn _ _ (hnn _) (hnn _)) (hnn _)) (hnn _)
    have hsum_ge := rSum_le_rSum (List.range P) fun x hx => rSum_le_rSum (List.range P) fun d hd => hterm_ge x hx d hd
    -- Compute `∑_{x, d < P} (if x < N/4 ∧ d < N/4 then α4 else 0) = (N/4)² * α4`:
    have hcnt_box : rSum (List.range P) (fun x => rSum (List.range P) (fun d => if x < N / 4 ∧ d < N / 4 then α4 else QRat.zero)) ≈q
        QRat.ofNat ((N / 4) * (N / 4)) * α4 := by
      have hcnt1 : ∀ (m : Nat) (c : QRat), m ≤ P →
          rSum (List.range P) (fun u => if u < m then c else QRat.zero) ≈q QRat.ofNat m * c := by
        intro m c hm
        have hgen : ∀ k : Nat, rSum (List.range k) (fun u => if u < m then c else QRat.zero) ≈q QRat.ofNat (min k m) * c := by
          intro k; induction k with
          | zero =>
            simp only [List.range_zero, rSum, Nat.zero_min, QRat.ofNat]
            unfold QRat.eqv QRat.zero; change 0 * ((1 * c.den : Nat) : Int) = (0 * c.num) * 1; grind
          | succ j ih =>
            rw [List.range_succ]
            have ha := rSum_append (List.range j) [j] (fun u => if u < m then c else QRat.zero)
            have ht : rSum [j] (fun u => if u < m then c else QRat.zero) ≈q (if j < m then c else QRat.zero) :=
              QRat.add_zero_eqv _
            have hcomb := QRat.eqv_trans ha (QRat.eqv_add_congr ih ht)
            by_cases hjm : j < m
            · simp only [hjm, ite_true] at hcomb ⊢
              have hm1 : min j m = j := by omega
              have hm2 : min (j + 1) m = j + 1 := by omega
              rw [hm1] at hcomb; rw [hm2]
              have hstep : QRat.ofNat j * c + c ≈q QRat.ofNat (j + 1) * c := by
                unfold QRat.eqv QRat.ofNat
                change (((j : Int) * c.num) * (c.den : Int) + c.num * ((1 * c.den : Nat) : Int)) * ((1 * c.den : Nat) : Int) =
                  (((j + 1 : Nat) : Int) * c.num) * (((1 * c.den) * c.den : Nat) : Int)
                simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]; grind
              exact QRat.eqv_trans hcomb hstep
            · simp only [hjm, ite_false] at hcomb ⊢
              have hm1 : min j m = m := by omega
              have hm2 : min (j + 1) m = m := by omega
              rw [hm1] at hcomb; rw [hm2]
              exact QRat.eqv_trans hcomb (QRat.add_zero_eqv _)
        have h := hgen P
        have hmin : min P m = m := by omega
        rwa [hmin] at h
      have hinner : ∀ x ∈ List.range P,
          rSum (List.range P) (fun d => if x < N / 4 ∧ d < N / 4 then α4 else QRat.zero) ≈q
          (if x < N / 4 then QRat.ofNat (N / 4) * α4 else QRat.zero) := by
        intro x _
        by_cases hx4 : x < N / 4
        · simp only [hx4, true_and, ite_true]; exact hcnt1 (N / 4) α4 (by omega)
        · simp only [hx4, false_and, ite_false]
          have h0 := rSum_const (List.range P) QRat.zero
          have hz : QRat.ofNat (List.range P).length * QRat.zero ≈q QRat.zero := by
            unfold QRat.eqv QRat.ofNat QRat.zero; change (((List.range P).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
          exact QRat.eqv_trans h0 hz
      have s1 := rSum_eqv_congr (List.range P) hinner
      have s2 := hcnt1 (N / 4) (QRat.ofNat (N / 4) * α4) (by omega)
      have s3 : QRat.ofNat (N / 4) * (QRat.ofNat (N / 4) * α4) ≈q QRat.ofNat ((N / 4) * (N / 4)) * α4 := by
        unfold QRat.eqv QRat.ofNat
        change (((N / 4 : Nat) : Int) * (((N / 4 : Nat) : Int) * α4.num)) * ((1 * α4.den : Nat) : Int) =
          ((((N / 4) * (N / 4) : Nat) : Int) * α4.num) * ((1 * (1 * α4.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
    have hD4_α4 : QRat.one ≤ QRat.ofNat (D ^ 4) * α4 := by
      have h2 := qrat_sq_le_sq (by decide : QRat.zero ≤ QRat.one) hα_lb
      have h4 := qrat_sq_le_sq (by decide : QRat.zero ≤ QRat.one * QRat.one) h2
      have hrew : ((QRat.ofNat D * α) * (QRat.ofNat D * α)) * ((QRat.ofNat D * α) * (QRat.ofNat D * α)) ≈q
          QRat.ofNat (D ^ 4) * α4 := by
        have hp4 : D ^ 4 = (D * D) * (D * D) := by simp [Nat.pow_succ]; grind
        rw [hp4]; unfold α4 QRat.eqv QRat.ofNat
        change ((((D : Int) * α.num) * ((D : Int) * α.num)) * (((D : Int) * α.num) * ((D : Int) * α.num))) *
            ((1 * ((α.den * α.den) * (α.den * α.den)) : Nat) : Int) =
          ((((D * D) * (D * D) : Nat) : Int) * ((α.num * α.num) * (α.num * α.num))) *
            ((((1 * α.den) * (1 * α.den)) * ((1 * α.den) * (1 * α.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left (by decide : QRat.one * QRat.one * (QRat.one * QRat.one) ≈q QRat.one)
        (QRat.le_of_eqv_right h4 hrew)
    have h32N : N * N ≤ 32 * ((N / 4) * (N / 4)) := by
      have h1 : 4 * (N / 4) + 3 ≥ N := by omega
      have h2 : 3 * N ≤ 4 * (4 * (N / 4)) := by omega
      have h3 : (3 * N) * (3 * N) ≤ (16 * (N / 4)) * (16 * (N / 4)) := Nat.mul_le_mul (by omega) (by omega)
      -- `9 * N^2 ≤ 256 * (N/4)^2`, so `9 * N^2 ≤ 9 * 32 * (N/4)^2 = 288 * (N/4)^2`!
      have h4 : 9 * (N * N) ≤ 288 * ((N / 4) * (N / 4)) := by grind
      omega
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (32 * D ^ 4))
      (QRat.le_of_eqv_left (QRat.eqv_symm hcnt_box) hsum_ge)
    have hlb : QRat.ofNat (N * N) ≤ QRat.ofNat (32 * D ^ 4) * (QRat.ofNat ((N / 4) * (N / 4)) * α4) := by
      have hre : QRat.ofNat (32 * D ^ 4) * (QRat.ofNat ((N / 4) * (N / 4)) * α4) ≈q
          QRat.ofNat (32 * ((N / 4) * (N / 4))) * (QRat.ofNat (D ^ 4) * α4) := by
        unfold QRat.eqv QRat.ofNat
        change (((32 * D ^ 4 : Nat) : Int) * ((((N / 4) * (N / 4) : Nat) : Int) * α4.num)) * ((1 * (1 * α4.den) : Nat) : Int) =
          (((32 * ((N / 4) * (N / 4)) : Nat) : Int) * (((D ^ 4 : Nat) : Int) * α4.num)) * ((1 * (1 * α4.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hstep1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (32 * ((N / 4) * (N / 4)))) hD4_α4
      have hstep2 : QRat.ofNat (N * N) ≤ QRat.ofNat (32 * ((N / 4) * (N / 4))) * QRat.one := by
        unfold QRat.ofNat QRat.one
        change ((N * N : Nat) : Int) * ((1 * 1 : Nat) : Int) ≤ (((32 * ((N / 4) * (N / 4)) : Nat) : Int) * 1) * 1
        simp only [Int.natCast_mul, Int.natCast_one]
        have := Int.ofNat_le.mpr h32N; simp only [Int.natCast_mul] at this; omega
      exact QRat.le_of_eqv_right (QRat.le_trans hstep2 hstep1) (QRat.eqv_symm hre)
    exact QRat.le_trans hlb hmul
  -- 3. Exact 4-term telescoping: `slopeForm αI⁴ - slopeForm indA⁴ = -(T₀ + T₁ + T₂ + T₃)`.
  let T₀ := slopeForm P 0 1 2 3 f indA indA indA
  let T₁ := slopeForm P 0 1 2 3 αI f indA indA
  let T₂ := slopeForm P 0 1 2 3 αI αI f indA
  let T₃ := slopeForm P 0 1 2 3 αI αI αI f
  have htel : slopeForm P 0 1 2 3 indA indA indA indA - slopeForm P 0 1 2 3 αI αI αI αI ≈q
      T₀ + T₁ + T₂ + T₃ := by
    have hpt : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : QRat,
        a0 * a1 * a2 * a3 - b0 * b1 * b2 * b3 ≈q
        (a0 - b0) * a1 * a2 * a3 + b0 * (a1 - b1) * a2 * a3 +
        b0 * b1 * (a2 - b2) * a3 + b0 * b1 * b2 * (a3 - b3) := by
      intro a0 a1 a2 a3 b0 b1 b2 b3
      -- Exact 3-step algebraic telescope using `x*y - z*w`!
      have hd0 : a0 * a1 * a2 * a3 - b0 * a1 * a2 * a3 ≈q (a0 - b0) * a1 * a2 * a3 := by
        have h := QRat.sub_mul_eqv a0 b0 a1
        exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_mul_congr h (QRat.eqv_refl a2)) (QRat.eqv_refl a3))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.sub_mul_eqv (a0 * a1) (b0 * a1) a2) (QRat.eqv_refl a3))
            (QRat.sub_mul_eqv (a0 * a1 * a2) (b0 * a1 * a2) a3)))
      have hd1 : b0 * a1 * a2 * a3 - b0 * b1 * a2 * a3 ≈q b0 * (a1 - b1) * a2 * a3 := by
        have h := QRat.mul_sub_eqv b0 a1 b1
        exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_mul_congr h (QRat.eqv_refl a2)) (QRat.eqv_refl a3))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.sub_mul_eqv (b0 * a1) (b0 * b1) a2) (QRat.eqv_refl a3))
            (QRat.sub_mul_eqv (b0 * a1 * a2) (b0 * b1 * a2) a3)))
      have hd2 : b0 * b1 * a2 * a3 - b0 * b1 * b2 * a3 ≈q b0 * b1 * (a2 - b2) * a3 := by
        have h := QRat.mul_sub_eqv (b0 * b1) a2 b2
        exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_mul_congr h (QRat.eqv_refl a3))
          (QRat.sub_mul_eqv (b0 * b1 * a2) (b0 * b1 * b2) a3))
      have hd3 : b0 * b1 * b2 * a3 - b0 * b1 * b2 * b3 ≈q b0 * b1 * b2 * (a3 - b3) :=
        QRat.eqv_symm (QRat.mul_sub_eqv (b0 * b1 * b2) a3 b3)
      have hchain : ∀ u0 u1 u2 u3 u4 : QRat, u0 - u4 ≈q ((u0 - u1) + (u1 - u2)) + (u2 - u3) + (u3 - u4) := by
        intro u0 u1 u2 u3 u4
        have hstep : ∀ x y z : QRat, x - z ≈q (x - y) + (y - z) := by
          intro x y z; unfold QRat.eqv
          change (x.num * (z.den : Int) - z.num * (x.den : Int)) * (((x.den * y.den) * (y.den * z.den) : Nat) : Int) =
            ((x.num * (y.den : Int) - y.num * (x.den : Int)) * ((y.den * z.den : Nat) : Int) +
             (y.num * (z.den : Int) - z.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int)) * ((x.den * z.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_trans (hstep u0 u3 u4) (QRat.eqv_add_congr
          (QRat.eqv_trans (hstep u0 u2 u3) (QRat.eqv_add_congr (hstep u0 u1 u2) (QRat.eqv_refl _)))
          (QRat.eqv_refl _))
      exact QRat.eqv_trans (hchain _ _ _ _ _)
        (QRat.eqv_add_congr (QRat.eqv_add_congr (QRat.eqv_add_congr hd0 hd1) hd2) hd3)
    have hs1 := QRat.eqv_symm (rSum_sub (List.range P)
      (fun x => rSum (List.range P) (fun d => indA ((x + 0 * d) % P) * indA ((x + 1 * d) % P) * indA ((x + 2 * d) % P) * indA ((x + 3 * d) % P)))
      (fun x => rSum (List.range P) (fun d => αI ((x + 0 * d) % P) * αI ((x + 1 * d) % P) * αI ((x + 2 * d) % P) * αI ((x + 3 * d) % P))))
    have hs2 := rSum_eqv_congr (List.range P) fun x _ => QRat.eqv_symm (rSum_sub (List.range P)
      (fun d => indA ((x + 0 * d) % P) * indA ((x + 1 * d) % P) * indA ((x + 2 * d) % P) * indA ((x + 3 * d) % P))
      (fun d => αI ((x + 0 * d) % P) * αI ((x + 1 * d) % P) * αI ((x + 2 * d) % P) * αI ((x + 3 * d) % P)))
    have hs3 := rSum_eqv_congr (List.range P) fun x _ => rSum_eqv_congr (List.range P) fun d _ =>
      hpt (indA ((x + 0 * d) % P)) (indA ((x + 1 * d) % P)) (indA ((x + 2 * d) % P)) (indA ((x + 3 * d) % P))
          (αI ((x + 0 * d) % P)) (αI ((x + 1 * d) % P)) (αI ((x + 2 * d) % P)) (αI ((x + 3 * d) % P))
    have hsplit : ∀ (a b c e : Nat → Nat → QRat),
        rSum (List.range P) (fun x => rSum (List.range P) (fun d => a x d + b x d + c x d + e x d)) ≈q
        rSum (List.range P) (fun x => rSum (List.range P) (fun d => a x d)) +
        rSum (List.range P) (fun x => rSum (List.range P) (fun d => b x d)) +
        rSum (List.range P) (fun x => rSum (List.range P) (fun d => c x d)) +
        rSum (List.range P) (fun x => rSum (List.range P) (fun d => e x d)) := by
      intro a b c e
      have h1 := rSum_eqv_congr (List.range P) fun x _ =>
        QRat.eqv_trans (rSum_add (List.range P) (fun d => a x d + b x d + c x d) (fun d => e x d))
          (QRat.eqv_add_congr (QRat.eqv_trans (rSum_add (List.range P) (fun d => a x d + b x d) (fun d => c x d))
            (QRat.eqv_add_congr (rSum_add (List.range P) (fun d => a x d) (fun d => b x d)) (QRat.eqv_refl _)))
            (QRat.eqv_refl _))
      have h2 := rSum_add (List.range P)
        (fun x => rSum (List.range P) (fun d => a x d) + rSum (List.range P) (fun d => b x d) + rSum (List.range P) (fun d => c x d))
        (fun x => rSum (List.range P) (fun d => e x d))
      have h3 := rSum_add (List.range P)
        (fun x => rSum (List.range P) (fun d => a x d) + rSum (List.range P) (fun d => b x d))
        (fun x => rSum (List.range P) (fun d => c x d))
      have h4 := rSum_add (List.range P)
        (fun x => rSum (List.range P) (fun d => a x d))
        (fun x => rSum (List.range P) (fun d => b x d))
      exact QRat.eqv_trans h1 (QRat.eqv_trans h2 (QRat.eqv_add_congr (QRat.eqv_trans h3 (QRat.eqv_add_congr h4 (QRat.eqv_refl _))) (QRat.eqv_refl _)))
    exact QRat.eqv_trans hs1 (QRat.eqv_trans hs2 (QRat.eqv_trans hs3 (hsplit _ _ _ _)))
  -- 4. Since `slopeForm αI⁴ ≥ N² / (32 D⁴)` and `slopeForm indA⁴ ≤ A.length ≤ N ≤ N² / (64 D⁴)`,
  --    `|T₀ + T₁ + T₂ + T₃| ≥ N² / (64 D⁴) ≥ P² / (4096 D⁴)`, so one `|T_i| ≥ P² / (16384 D⁴)`!
  have hsum_lb : QRat.ofNat (P * P) ≤ QRat.ofNat (4096 * D ^ 4) * (qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃) := by
    have hdiff_ge : QRat.ofNat (N * N) ≤ QRat.ofNat (64 * D ^ 4) * (slopeForm P 0 1 2 3 αI αI αI αI - slopeForm P 0 1 2 3 indA indA indA indA) := by
      have h1 := hcountI
      have h2 : QRat.ofNat (64 * D ^ 4) * slopeForm P 0 1 2 3 indA indA indA indA ≤ QRat.ofNat (N * N) := by
        have hm := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (64 * D ^ 4)) hcountA
        have h64 : 64 * D ^ 4 * A.length ≤ N * N := by
          have hstep : 64 * D ^ 4 * A.length ≤ 64 * D ^ 4 * N := Nat.mul_le_mul_left _ hAleN
          have hstep2 : 64 * D ^ 4 * N ≤ N * N := Nat.mul_le_mul_right N hN_large
          exact Nat.le_trans hstep hstep2
        exact QRat.le_trans hm (by
          unfold QRat.ofNat; change (((64 * D ^ 4 : Nat) : Int) * (A.length : Int)) * 1 ≤ ((N * N : Nat) : Int) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]
          have := Int.ofNat_le.mpr h64; simp only [Int.natCast_mul] at this; omega)
      -- `2 * (32 D⁴ * S_I) - 64 D⁴ * S_A ≥ 2 N² - N² = N²`!
      let SI := slopeForm P 0 1 2 3 αI αI αI αI
      let SA := slopeForm P 0 1 2 3 indA indA indA indA
      change ((N * N : Nat) : Int) * ((1 * SI.den : Nat) : Int) ≤ (((32 * D ^ 4 : Nat) : Int) * SI.num) * 1 at h1
      change (((64 * D ^ 4 : Nat) : Int) * SA.num) * 1 ≤ ((N * N : Nat) : Int) * ((1 * SA.den : Nat) : Int) at h2
      change ((N * N : Nat) : Int) * ((1 * (SI.den * SA.den) : Nat) : Int) ≤
        (((64 * D ^ 4 : Nat) : Int) * (SI.num * (SA.den : Int) - SA.num * (SI.den : Int))) * 1
      simp only [Int.natCast_mul, Int.natCast_one] at h1 h2 ⊢
      have hSId := QRat.den_int_pos SI; have hSAd := QRat.den_int_pos SA
      have ha := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hSAd)
      have hb := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hSId)
      grind
    have hP2_le : P * P ≤ 64 * (N * N) := by
      have h1 := Nat.mul_le_mul hP_le hP_le; grind
    have hneg_eq : slopeForm P 0 1 2 3 αI αI αI αI - slopeForm P 0 1 2 3 indA indA indA indA ≈q
        -(T₀ + T₁ + T₂ + T₃) := by
      have h1 : slopeForm P 0 1 2 3 αI αI αI αI - slopeForm P 0 1 2 3 indA indA indA indA ≈q
          -(slopeForm P 0 1 2 3 indA indA indA indA - slopeForm P 0 1 2 3 αI αI αI αI) := by
        let u := slopeForm P 0 1 2 3 αI αI αI αI; let v := slopeForm P 0 1 2 3 indA indA indA indA
        unfold QRat.eqv
        change (u.num * (v.den : Int) - v.num * (u.den : Int)) * ((v.den * u.den : Nat) : Int) =
          (-(v.num * (u.den : Int) - u.num * (v.den : Int))) * ((u.den * v.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_trans h1 (QRat.eqv_neg_congr htel)
    have htri : -(T₀ + T₁ + T₂ + T₃) ≤ qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃ :=
      QRat.le_trans (neg_le_qAbs _)
        (QRat.le_trans (qAbs_add_le _ _)
          (QRat.add_le_add (QRat.le_trans (qAbs_add_le _ _)
            (QRat.add_le_add (qAbs_add_le _ _) (QRat.le_refl _))) (QRat.le_refl _)))
    have hP_step := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 64) hdiff_ge
    have hP_lb : QRat.ofNat (P * P) ≤ QRat.ofNat 64 * QRat.ofNat (N * N) := by
      unfold QRat.ofNat; change ((P * P : Nat) : Int) * ((1 * 1 : Nat) : Int) ≤ (64 * ((N * N : Nat) : Int)) * 1
      simp only [Int.natCast_mul, Int.natCast_one]
      have := Int.ofNat_le.mpr hP2_le; simp only [Int.natCast_mul] at this; omega
    have hcomb := QRat.le_trans hP_lb hP_step
    have hre : QRat.ofNat 64 * (QRat.ofNat (64 * D ^ 4) * (slopeForm P 0 1 2 3 αI αI αI αI - slopeForm P 0 1 2 3 indA indA indA indA)) ≈q
        QRat.ofNat (4096 * D ^ 4) * (-(T₀ + T₁ + T₂ + T₃)) := by
      have m1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat 64))
        (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (64 * D ^ 4))) hneg_eq)
      have m2 : QRat.ofNat 64 * (QRat.ofNat (64 * D ^ 4) * (-(T₀ + T₁ + T₂ + T₃))) ≈q
          QRat.ofNat (4096 * D ^ 4) * (-(T₀ + T₁ + T₂ + T₃)) := by
        unfold QRat.eqv QRat.ofNat; let X := -(T₀ + T₁ + T₂ + T₃)
        change (64 * (((64 * D ^ 4 : Nat) : Int) * X.num)) * ((1 * X.den : Nat) : Int) =
          (((4096 * D ^ 4 : Nat) : Int) * X.num) * ((1 * (1 * X.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans m1 m2
    exact QRat.le_trans (QRat.le_of_eqv_right hcomb hre)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (4096 * D ^ 4)) htri)
  -- Pick the largest among `qAbs T₀, qAbs T₁, qAbs T₂, qAbs T₃`:
  have hex_big : QRat.ofNat (P * P) ≤ QRat.ofNat (16384 * D ^ 4) * qAbs T₀ ∨
      QRat.ofNat (P * P) ≤ QRat.ofNat (16384 * D ^ 4) * qAbs T₁ ∨
      QRat.ofNat (P * P) ≤ QRat.ofNat (16384 * D ^ 4) * qAbs T₂ ∨
      QRat.ofNat (P * P) ≤ QRat.ofNat (16384 * D ^ 4) * qAbs T₃ := by
    apply Classical.byContradiction; intro hnot
    have hlt0 := qrat_lt_of_not_le (fun h => hnot (Or.inl h))
    have hlt1 := qrat_lt_of_not_le (fun h => hnot (Or.inr (Or.inl h)))
    have hlt2 := qrat_lt_of_not_le (fun h => hnot (Or.inr (Or.inr (Or.inl h))))
    have hlt3 := qrat_lt_of_not_le (fun h => hnot (Or.inr (Or.inr (Or.inr h))))
    have hadd4 : ∀ a b c d U : QRat, a < U → b < U → c < U → d < U → a + b + c + d < QRat.ofNat 4 * U := by
      intro a b c d U ha hb hc hd
      have hle_lt : ∀ x y z w : QRat, x < y → z < w → x + z < y + w := by
        intro x y z w h1 h2
        change x.num * (y.den : Int) < y.num * (x.den : Int) at h1
        change z.num * (w.den : Int) < w.num * (z.den : Int) at h2
        change (x.num * (z.den : Int) + z.num * (x.den : Int)) * ((y.den * w.den : Nat) : Int) <
          (y.num * (w.den : Int) + w.num * (y.den : Int)) * ((x.den * z.den : Nat) : Int)
        simp only [Int.natCast_mul]
        have hxd := QRat.den_int_pos x; have hyd := QRat.den_int_pos y
        have hzd := QRat.den_int_pos z; have hwd := QRat.den_int_pos w
        have m1 := Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos hzd hwd)
        have m2 := Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos hxd hyd)
        grind
      have hs := hle_lt _ _ _ _ (hle_lt _ _ _ _ (hle_lt _ _ _ _ ha hb) hc) hd
      have h4U : U + U + U + U ≈q QRat.ofNat 4 * U := by
        unfold QRat.eqv QRat.ofNat
        change ((((U.num * (U.den : Int) + U.num * (U.den : Int)) * (U.den : Int) + U.num * ((U.den * U.den : Nat) : Int)) * (U.den : Int) +
            U.num * (((U.den * U.den) * U.den : Nat) : Int))) * ((1 * U.den : Nat) : Int) =
          (4 * U.num) * ((((U.den * U.den) * U.den) * U.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      change (a + b + c + d).num * ((U + U + U + U).den : Int) < (U + U + U + U).num * ((a + b + c + d).den : Int) at hs
      unfold QRat.eqv at h4U
      have h1d := QRat.den_int_pos (U + U + U + U); have h2d := QRat.den_int_pos (QRat.ofNat 4 * U)
      have h3d := QRat.den_int_pos (a + b + c + d)
      change (a + b + c + d).num * ((QRat.ofNat 4 * U).den : Int) < (QRat.ofNat 4 * U).num * ((a + b + c + d).den : Int)
      have m1 := Int.mul_lt_mul_of_pos_right hs h2d
      have m2 : (U + U + U + U).num * ((a + b + c + d).den : Int) * ((QRat.ofNat 4 * U).den : Int) =
          (QRat.ofNat 4 * U).num * ((a + b + c + d).den : Int) * ((U + U + U + U).den : Int) := by grind
      have m3 : (a + b + c + d).num * ((QRat.ofNat 4 * U).den : Int) * ((U + U + U + U).den : Int) <
          (QRat.ofNat 4 * U).num * ((a + b + c + d).den : Int) * ((U + U + U + U).den : Int) := by grind
      exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt h1d)
    have h4 := hadd4 _ _ _ _ (QRat.ofNat (P * P)) hlt0 hlt1 hlt2 hlt3
    -- `16384 * D⁴ * (|T₀|+|T₁|+|T₂|+|T₃|) < 4 * P²`, contradicting `4 * P² ≤ 16384 * D⁴ * (|T₀|+|T₁|+|T₂|+|T₃|)`!
    have hdist : QRat.ofNat (16384 * D ^ 4) * qAbs T₀ + QRat.ofNat (16384 * D ^ 4) * qAbs T₁ +
        QRat.ofNat (16384 * D ^ 4) * qAbs T₂ + QRat.ofNat (16384 * D ^ 4) * qAbs T₃ ≈q
        QRat.ofNat 4 * (QRat.ofNat (4096 * D ^ 4) * (qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃)) := by
      have s1 := QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat (16384 * D ^ 4)) (qAbs T₀ + qAbs T₁ + qAbs T₂) (qAbs T₃))
      have s2 := QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat (16384 * D ^ 4)) (qAbs T₀ + qAbs T₁) (qAbs T₂))
      have s3 := QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat (16384 * D ^ 4)) (qAbs T₀) (qAbs T₁))
      have s4 := QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_trans (QRat.eqv_add_congr s3 (QRat.eqv_refl _)) s2) (QRat.eqv_refl _)) s1
      have s5 : QRat.ofNat (16384 * D ^ 4) * (qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃) ≈q
          QRat.ofNat 4 * (QRat.ofNat (4096 * D ^ 4) * (qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃)) := by
        unfold QRat.eqv QRat.ofNat; let X := qAbs T₀ + qAbs T₁ + qAbs T₂ + qAbs T₃
        change (((16384 * D ^ 4 : Nat) : Int) * X.num) * ((1 * (1 * X.den) : Nat) : Int) =
          (4 * (((4096 * D ^ 4 : Nat) : Int) * X.num)) * ((1 * X.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans s4 s5
    have hge := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 4) hsum_lb
    have hge' := QRat.le_of_eqv_right hge (QRat.eqv_symm hdist)
    let L := QRat.ofNat (16384 * D ^ 4) * qAbs T₀ + QRat.ofNat (16384 * D ^ 4) * qAbs T₁ +
      QRat.ofNat (16384 * D ^ 4) * qAbs T₂ + QRat.ofNat (16384 * D ^ 4) * qAbs T₃
    let R := QRat.ofNat 4 * QRat.ofNat (P * P)
    change L.num * (R.den : Int) < R.num * (L.den : Int) at h4
    change R.num * (L.den : Int) ≤ L.num * (R.den : Int) at hge'
    omega
  -- 5. Apply `gvn_4slope_u3_bound` to whichever `T_i` is large!
  have hindA_bd : ∀ x, x < P → qAbs (indA x) ≤ QRat.one := fun x _ => by
    dsimp only [indA]; by_cases h : x ∈ A <;> simp [h] <;> decide
  have hαI_bd : ∀ x, x < P → qAbs (αI x) ≤ QRat.one := fun x _ => by
    dsimp only [αI, indI]; by_cases h : x < N <;> simp only [h, ite_true, ite_false]
    · exact qAbs_mul_le_one (qAbs_le_iff.mpr ⟨QRat.le_trans (by decide) hα_nn, hα_le1⟩) (by decide)
    · exact qAbs_mul_le_one (qAbs_le_iff.mpr ⟨QRat.le_trans (by decide) hα_nn, hα_le1⟩) (by decide)
  have h8step : ∀ (T : QRat),
      QRat.ofNat (P * P) ≤ QRat.ofNat (16384 * D ^ 4) * qAbs T →
      ((T * T) * (T * T)) * ((T * T) * (T * T)) ≤ QRat.ofNat (P ^ 12) * U3Raw P f →
      QRat.ofNat (P * P * P * P) ≤ QRat.ofNat (2 ^ 112 * D ^ 32) * U3Raw P f := by
    intro T hlb hT8
    have h2 := qrat_sq_le_sq (qrat_ofNat_nonneg (P * P)) hlb
    have h4 := qrat_sq_le_sq (QRat.sq_nonneg _) h2
    have h8 := qrat_sq_le_sq (QRat.sq_nonneg _) h4
    -- Simplify LHS = `P^16` and RHS = `(2^112 * D^32) * T^8`:
    have hT8_eq : (((QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T)) *
        ((QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T))) *
        (((QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T)) *
        ((QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T))) ≈q
        QRat.ofNat (2 ^ 112 * D ^ 32) * (((T * T) * (T * T)) * ((T * T) * (T * T))) := by
      have hsq2 : (QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T) ≈q
          QRat.ofNat ((16384 * D ^ 4) ^ 2) * (T * T) := by
        have hq := qAbs_sq_eqv T
        have h1 : (QRat.ofNat (16384 * D ^ 4) * qAbs T) * (QRat.ofNat (16384 * D ^ 4) * qAbs T) ≈q
            QRat.ofNat ((16384 * D ^ 4) ^ 2) * (qAbs T * qAbs T) := by
          unfold QRat.eqv QRat.ofNat; let a := qAbs T; let K := 16384 * D ^ 4
          have hsq : K ^ 2 = K * K := by simp [Nat.pow_succ]
          rw [hsq]
          change (((K : Int) * a.num) * ((K : Int) * a.num)) * ((1 * (a.den * a.den) : Nat) : Int) =
            (((K * K : Nat) : Int) * (a.num * a.num)) * (((1 * a.den) * (1 * a.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) hq)
      have hpow4 : (QRat.ofNat ((16384 * D ^ 4) ^ 2) * (T * T)) * (QRat.ofNat ((16384 * D ^ 4) ^ 2) * (T * T)) ≈q
          QRat.ofNat ((16384 * D ^ 4) ^ 4) * ((T * T) * (T * T)) := by
        unfold QRat.eqv QRat.ofNat; let a := T * T; let K := (16384 * D ^ 4) ^ 2
        have hp : (16384 * D ^ 4) ^ 4 = K * K := by dsimp only [K]; rw [← Nat.pow_add]
        rw [hp]
        change (((K : Int) * a.num) * ((K : Int) * a.num)) * ((1 * (a.den * a.den) : Nat) : Int) =
          (((K * K : Nat) : Int) * (a.num * a.num)) * (((1 * a.den) * (1 * a.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hpow8 : (QRat.ofNat ((16384 * D ^ 4) ^ 4) * ((T * T) * (T * T))) *
          (QRat.ofNat ((16384 * D ^ 4) ^ 4) * ((T * T) * (T * T))) ≈q
          QRat.ofNat (2 ^ 112 * D ^ 32) * (((T * T) * (T * T)) * ((T * T) * (T * T))) := by
        unfold QRat.eqv QRat.ofNat; let a := (T * T) * (T * T); let K := (16384 * D ^ 4) ^ 4
        have hp : 2 ^ 112 * D ^ 32 = K * K := by
          dsimp only [K]; rw [← Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul]
        rw [hp]
        change (((K : Int) * a.num) * ((K : Int) * a.num)) * ((1 * (a.den * a.den) : Nat) : Int) =
          (((K * K : Nat) : Int) * (a.num * a.num)) * (((1 * a.den) * (1 * a.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have s2 := QRat.eqv_trans (QRat.eqv_mul_congr hsq2 hsq2) hpow4
      exact QRat.eqv_trans (QRat.eqv_mul_congr s2 s2) hpow8
    have hP16 : QRat.ofNat (P ^ 16) ≈q (((QRat.ofNat (P * P) * QRat.ofNat (P * P)) *
        (QRat.ofNat (P * P) * QRat.ofNat (P * P))) *
        ((QRat.ofNat (P * P) * QRat.ofNat (P * P)) * (QRat.ofNat (P * P) * QRat.ofNat (P * P)))) := by
      have hp : P ^ 16 = (((P * P) * (P * P)) * ((P * P) * (P * P))) * (((P * P) * (P * P)) * ((P * P) * (P * P))) := by
        simp [Nat.pow_succ]; grind
      rw [hp]; unfold QRat.eqv QRat.ofNat
      change (((((P * P) * (P * P)) * ((P * P) * (P * P))) * (((P * P) * (P * P)) * ((P * P) * (P * P))) : Nat) : Int) *
          ((((((1 * 1) * (1 * 1)) * ((1 * 1) * (1 * 1))) * (((1 * 1) * (1 * 1)) * ((1 * 1) * (1 * 1)))) : Nat) : Int) =
        (((((P * P : Nat) : Int) * ((P * P : Nat) : Int)) * (((P * P : Nat) : Int) * ((P * P : Nat) : Int))) *
         ((((P * P : Nat) : Int) * ((P * P : Nat) : Int)) * (((P * P : Nat) : Int) * ((P * P : Nat) : Int)))) * 1
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hcomb := QRat.le_trans (QRat.le_of_eqv_left hP16 (QRat.le_of_eqv_right h8 hT8_eq))
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (2 ^ 112 * D ^ 32)) hT8)
    -- Cancel `P^12` from `P^16 ≤ (2^112 * D^32) * (P^12 * U3Raw P f)`!
    let U := U3Raw P f
    have hP12_pos : (0 : Int) < ((P ^ 12 : Nat) : Int) := by
      have : 0 < P ^ 12 := Nat.pow_pos (by omega); omega
    change ((P ^ 16 : Nat) : Int) * ((1 * (1 * U.den) : Nat) : Int) ≤
      (((2 ^ 112 * D ^ 32 : Nat) : Int) * (((P ^ 12 : Nat) : Int) * U.num)) * 1 at hcomb
    change ((P * P * P * P : Nat) : Int) * ((1 * U.den : Nat) : Int) ≤
      (((2 ^ 112 * D ^ 32 : Nat) : Int) * U.num) * 1
    have hp16 : P ^ 16 = P ^ 12 * (P * P * P * P) := by
      have h4 : P * P * P * P = P ^ 4 := by simp [Nat.pow_succ]
      rw [h4, ← Nat.pow_add]
    rw [hp16] at hcomb
    simp only [Int.natCast_mul, Int.natCast_one] at hcomb ⊢
    have hcan : ((P ^ 12 : Nat) : Int) * (((P : Int) * (P : Int) * (P : Int) * (P : Int)) * (U.den : Int)) ≤
        ((P ^ 12 : Nat) : Int) * (((2 ^ 112 * D ^ 32 : Nat) : Int) * U.num) := by grind
    have hres := Int.le_of_mul_le_mul_left hcan hP12_pos
    grind
  have hP4 : 4 < P := by omega
  rcases hex_big with h0 | h1 | h2 | h3
  · -- `T₀ = slopeForm 0 1 2 3 f indA indA indA = slopeForm 1 2 3 0 indA indA indA f`
    have hperm : T₀ ≈q slopeForm P 1 2 3 0 indA indA indA f := by
      apply rSum_eqv_congr (List.range P); intro x _
      apply rSum_eqv_congr (List.range P); intro d _
      let a := f ((x + 0 * d) % P); let b := indA ((x + 1 * d) % P)
      let c := indA ((x + 2 * d) % P); let e := indA ((x + 3 * d) % P)
      unfold QRat.eqv
      change (((a.num * b.num) * c.num) * e.num) * ((((b.den * c.den) * e.den) * a.den : Nat) : Int) =
        (((b.num * c.num) * e.num) * a.num) * ((((a.den * b.den) * c.den) * e.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hgvn := gvn_4slope_u3_bound (s₀ := 1) (s₁ := 2) (s₂ := 3) (s₃ := 0) hP_prime
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      indA indA indA f hindA_bd hindA_bd hindA_bd hf_bd
    have hT8 := QRat.le_of_eqv_left (QRat.eqv_mul_congr
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))) hgvn
    exact h8step T₀ h0 hT8
  · -- `T₁ = slopeForm 0 1 2 3 αI f indA indA = slopeForm 0 2 3 1 αI indA indA f`
    have hperm : T₁ ≈q slopeForm P 0 2 3 1 αI indA indA f := by
      apply rSum_eqv_congr (List.range P); intro x _
      apply rSum_eqv_congr (List.range P); intro d _
      let a := αI ((x + 0 * d) % P); let b := f ((x + 1 * d) % P)
      let c := indA ((x + 2 * d) % P); let e := indA ((x + 3 * d) % P)
      unfold QRat.eqv
      change (((a.num * b.num) * c.num) * e.num) * ((((a.den * c.den) * e.den) * b.den : Nat) : Int) =
        (((a.num * c.num) * e.num) * b.num) * ((((a.den * b.den) * c.den) * e.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hgvn := gvn_4slope_u3_bound (s₀ := 0) (s₁ := 2) (s₂ := 3) (s₃ := 1) hP_prime
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      αI indA indA f hαI_bd hindA_bd hindA_bd hf_bd
    have hT8 := QRat.le_of_eqv_left (QRat.eqv_mul_congr
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))) hgvn
    exact h8step T₁ h1 hT8
  · -- `T₂ = slopeForm 0 1 2 3 αI αI f indA = slopeForm 0 1 3 2 αI αI indA f`
    have hperm : T₂ ≈q slopeForm P 0 1 3 2 αI αI indA f := by
      apply rSum_eqv_congr (List.range P); intro x _
      apply rSum_eqv_congr (List.range P); intro d _
      let a := αI ((x + 0 * d) % P); let b := αI ((x + 1 * d) % P)
      let c := f ((x + 2 * d) % P); let e := indA ((x + 3 * d) % P)
      unfold QRat.eqv
      change (((a.num * b.num) * c.num) * e.num) * ((((a.den * b.den) * e.den) * c.den : Nat) : Int) =
        (((a.num * b.num) * e.num) * c.num) * ((((a.den * b.den) * c.den) * e.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hgvn := gvn_4slope_u3_bound (s₀ := 0) (s₁ := 1) (s₂ := 3) (s₃ := 2) hP_prime
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      αI αI indA f hαI_bd hαI_bd hindA_bd hf_bd
    have hT8 := QRat.le_of_eqv_left (QRat.eqv_mul_congr
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))
      (QRat.eqv_mul_congr (QRat.eqv_mul_congr hperm hperm) (QRat.eqv_mul_congr hperm hperm))) hgvn
    exact h8step T₂ h2 hT8
  · -- `T₃ = slopeForm 0 1 2 3 αI αI αI f`: already in slot 3!
    have hgvn := gvn_4slope_u3_bound (s₀ := 0) (s₁ := 1) (s₂ := 2) (s₃ := 3) hP_prime
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      αI αI αI f hαI_bd hαI_bd hαI_bd hf_bd
    exact h8step T₃ h3 hgvn

/-! ### Section 4: Universal Exact-Rational DFT Convolution & Parseval Helpers -/

/-- Exact character-difference norm bound for `χ(a) * χ(b) - χ(a + b)` and `χ(a) * conj(χ(b)) - χ(subMod P a b)`. -/
private theorem χ_mul_sub_χ_add_normSq {P E : Nat} (hP : 3 ≤ P) (R : RatRootOfUnity P E) (a b : Nat) :
    (χ R.ω P a * χ R.ω P b - χ R.ω P (a + b)).normSq ≤ (R.ω.pow P - GaussRat.one).normSq := by
  have hsym : (χ R.ω P a * χ R.ω P b - χ R.ω P (a + b)).normSq ≈q
      (χ R.ω P (a + b) - χ R.ω P a * χ R.ω P b).normSq := by
    have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
      intro u v; unfold QRat.eqv
      change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) *
          (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
        ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) *
          (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
  exact QRat.le_of_eqv_left hsym (χ_add_approx R.unit P (by omega) a b)

/-- `|χ(a) * conj(χ(b)) - χ(subMod P a b)|² ≤ 4 |ω^P - 1|²`. -/
private theorem χ_mul_conj_sub_χ_subMod_normSq {P E : Nat} (hP : 3 ≤ P) (R : RatRootOfUnity P E) (a b : Nat) :
    (χ R.ω P a * (χ R.ω P b).conj - χ R.ω P (subMod P a b)).normSq ≤
    QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq := by
  have hsub : χ R.ω P (subMod P a b) = χ R.ω P (a + negMod P b) := by
    unfold χ; rw [subMod_eq_addMod_negMod]; unfold addMod; rw [Nat.mod_mod]
  rw [hsub]
  let t1 := χ R.ω P a * ((χ R.ω P b).conj - χ R.ω P (negMod P b))
  let t2 := χ R.ω P a * χ R.ω P (negMod P b) - χ R.ω P (a + negMod P b)
  have hsp : χ R.ω P a * (χ R.ω P b).conj - χ R.ω P (a + negMod P b) ≈g t1 + t2 := by
    have h1 := GaussRat.mul_sub_eqv (χ R.ω P a) (χ R.ω P b).conj (χ R.ω P (negMod P b))
    have qtel : ∀ u v m : QRat, u - v ≈q (u - m) + (m - v) := by
      intro u v m; unfold QRat.eqv
      change (u.num * (v.den : Int) - v.num * (u.den : Int)) * (((u.den * m.den) * (m.den * v.den) : Nat) : Int) =
        ((u.num * (m.den : Int) - m.num * (u.den : Int)) * ((m.den * v.den : Nat) : Int) +
          (m.num * (v.den : Int) - v.num * (m.den : Int)) * ((u.den * m.den : Nat) : Int)) *
          ((u.den * v.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hmid : χ R.ω P a * (χ R.ω P b).conj - χ R.ω P (a + negMod P b) ≈g
        (χ R.ω P a * (χ R.ω P b).conj - χ R.ω P a * χ R.ω P (negMod P b)) + t2 :=
      ⟨qtel _ _ _, qtel _ _ _⟩
    exact GaussRat.eqv_trans hmid
      (GaussRat.eqv_add_congr (GaussRat.eqv_symm h1) (GaussRat.eqv_refl _))
  have ht1 : t1.normSq ≤ (R.ω.pow P - GaussRat.one).normSq := by
    have hm := normSq_mul (χ R.ω P a) ((χ R.ω P b).conj - χ R.ω P (negMod P b))
    have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (χ_normSq R.unit P a) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
    have hsym : ((χ R.ω P b).conj - χ R.ω P (negMod P b)).normSq ≈q (χ R.ω P (negMod P b) - (χ R.ω P b).conj).normSq := by
      have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
        intro u v; unfold QRat.eqv
        change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) *
            (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
          ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) *
            (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
    have hneg_eq : (P - b % P) % P = negMod P b := rfl
    have hc := χ_conj_approx R.unit P (by omega) b
    rw [hneg_eq] at hc
    exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hsym) hc
  have ht2 := χ_mul_sub_χ_add_normSq hP R a (negMod P b)
  have hcomb := QRat.le_trans (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) (normSq_add_le_two t1 t2))
    (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) ht1)
                     (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) ht2))
  have h4eq : QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq + QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq ≈q
      QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq := by
    unfold QRat.eqv QRat.ofInt QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
    change ((2 * W.num) * ((1 * W.den : Nat) : Int) + (2 * W.num) * ((1 * W.den : Nat) : Int)) * ((1 * W.den : Nat) : Int) =
      (4 * W.num) * (((1 * W.den) * (1 * W.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_right hcomb h4eq

/-- Generic `|u|² - |v|²` stability lemma when `|u|² ≤ B²`, `|v|² ≤ B²`, and `|u - v|² ≤ δ²`:
    `E * ||u|² - |v|²| ≤ ...` via `(|u|² - |v|²)² ≤ 4 (|u|² + |v|²) |u - v|²` (zero square roots!). -/
theorem normSq_diff_sq_le (u v : GaussRat) :
    (u.normSq - v.normSq) * (u.normSq - v.normSq) ≤
    QRat.ofNat 4 * (u.normSq + v.normSq) * (u - v).normSq := by
  -- Identity: `|u|² - |v|² = (u.re - v.re)(u.re + v.re) + (u.im - v.im)(u.im + v.im)`,
  -- by 2D Cauchy–Schwarz: `(a x + b y)² ≤ (a² + b²)(x² + y²)`, and `(u+v).normSq ≤ 2(|u|² + |v|²)`.
  have hcs2 : ∀ a b x y : QRat, (a * x + b * y) * (a * x + b * y) ≤ (a * a + b * b) * (x * x + y * y) := by
    intro a b x y
    have hdiff : (a * a + b * b) * (x * x + y * y) - (a * x + b * y) * (a * x + b * y) ≈q
        (a * y - b * x) * (a * y - b * x) := by
      unfold QRat.eqv
      change ((((a.num * a.num) * ((b.den * b.den : Nat) : Int) + (b.num * b.num) * ((a.den * a.den : Nat) : Int)) *
          ((x.num * x.num) * ((y.den * y.den : Nat) : Int) + (y.num * y.num) * ((x.den * x.den : Nat) : Int))) *
          ((((a.den * x.den) * (b.den * y.den)) * ((a.den * x.den) * (b.den * y.den)) : Nat) : Int) -
          (((a.num * x.num) * ((b.den * y.den : Nat) : Int) + (b.num * y.num) * ((a.den * x.den : Nat) : Int)) *
           ((a.num * x.num) * ((b.den * y.den : Nat) : Int) + (b.num * y.num) * ((a.den * x.den : Nat) : Int))) *
          ((((a.den * a.den) * (b.den * b.den)) * ((x.den * x.den) * (y.den * y.den)) : Nat) : Int)) *
          (((a.den * y.den * (b.den * x.den)) * (a.den * y.den * (b.den * x.den)) : Nat) : Int) =
        (((a.num * y.num) * ((b.den * x.den : Nat) : Int) - (b.num * x.num) * ((a.den * y.den : Nat) : Int)) *
         ((a.num * y.num) * ((b.den * x.den : Nat) : Int) - (b.num * x.num) * ((a.den * y.den : Nat) : Int))) *
        (((((a.den * a.den) * (b.den * b.den)) * ((x.den * x.den) * (y.den * y.den))) *
          (((a.den * x.den) * (b.den * y.den)) * ((a.den * x.den) * (b.den * y.den))) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hnn := QRat.le_of_eqv_right (QRat.sq_nonneg (a * y - b * x)) (QRat.eqv_symm hdiff)
    change (0 : Int) * _ ≤ _ at hnn
    let L := (a * x + b * y) * (a * x + b * y)
    let R := (a * a + b * b) * (x * x + y * y)
    change (0 : Int) * ((R.den * L.den : Nat) : Int) ≤ (R.num * (L.den : Int) - L.num * (R.den : Int)) * 1 at hnn
    change L.num * (R.den : Int) ≤ R.num * (L.den : Int); omega
  have hfac : u.normSq - v.normSq ≈q (u.re - v.re) * (u.re + v.re) + (u.im - v.im) * (u.im + v.im) := by
    have h1 : ∀ p q : QRat, p * p - q * q ≈q (p - q) * (p + q) := by
      intro p q; unfold QRat.eqv
      change ((p.num * p.num) * ((q.den * q.den : Nat) : Int) - (q.num * q.num) * ((p.den * p.den : Nat) : Int)) *
          (((p.den * q.den) * (p.den * q.den) : Nat) : Int) =
        ((p.num * (q.den : Int) - q.num * (p.den : Int)) * (p.num * (q.den : Int) + q.num * (p.den : Int))) *
          (((p.den * p.den) * (q.den * q.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have hsub : (u.re * u.re + u.im * u.im) - (v.re * v.re + v.im * v.im) ≈q
        (u.re * u.re - v.re * v.re) + (u.im * u.im - v.im * v.im) := by
      let a := u.re * u.re; let b := u.im * u.im; let c := v.re * v.re; let d := v.im * v.im
      unfold QRat.eqv
      change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((c.den * d.den : Nat) : Int) -
          (c.num * (d.den : Int) + d.num * (c.den : Int)) * ((a.den * b.den : Nat) : Int)) *
          (((a.den * c.den) * (b.den * d.den) : Nat) : Int) =
        ((a.num * (c.den : Int) - c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) +
         (b.num * (d.den : Int) - d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)) *
          (((a.den * b.den) * (c.den * d.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans hsub (QRat.eqv_add_congr (h1 u.re v.re) (h1 u.im v.im))
  have h1 := QRat.le_of_eqv_left (QRat.eqv_mul_congr hfac hfac)
    (hcs2 (u.re - v.re) (u.im - v.im) (u.re + v.re) (u.im + v.im))
  have hsum_le : (u.re + v.re) * (u.re + v.re) + (u.im + v.im) * (u.im + v.im) ≤
      QRat.ofInt 2 * u.normSq + QRat.ofInt 2 * v.normSq := normSq_add_le_two u v
  have h2 := QRat.le_trans h1 (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (u - v)) hsum_le)
  have hre : (u - v).normSq * (QRat.ofInt 2 * u.normSq + QRat.ofInt 2 * v.normSq) ≤
      QRat.ofNat 4 * (u.normSq + v.normSq) * (u - v).normSq := by
    have heq : (u - v).normSq * (QRat.ofInt 2 * u.normSq + QRat.ofInt 2 * v.normSq) ≈q
        QRat.ofNat 2 * (u.normSq + v.normSq) * (u - v).normSq := by
      unfold QRat.eqv QRat.ofInt QRat.ofNat; let a := u.normSq; let b := v.normSq; let d := (u - v).normSq
      change (d.num * ((2 * a.num) * ((1 * b.den : Nat) : Int) + (2 * b.num) * ((1 * a.den : Nat) : Int))) *
          (((1 * (a.den * b.den)) * d.den : Nat) : Int) =
        ((2 * (a.num * (b.den : Int) + b.num * (a.den : Int))) * d.num) *
          ((d.den * ((1 * a.den) * (1 * b.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hnn_ab : QRat.zero ≤ (u.normSq + v.normSq) * (u - v).normSq := by
      have h1 := QRat.add_le_add (GaussRat.normSq_nonneg u) (GaussRat.normSq_nonneg v)
      have h2 := GaussRat.normSq_nonneg (u - v)
      let x := u.normSq + v.normSq; let y := (u - v).normSq
      have hx : QRat.zero ≤ x := QRat.le_of_eqv_left (by decide : QRat.zero + QRat.zero ≈q QRat.zero) h1
      change (0 : Int) * (x.den : Int) ≤ x.num * 1 at hx
      change (0 : Int) * (y.den : Int) ≤ y.num * 1 at h2
      change (0 : Int) * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * 1
      have := Int.mul_nonneg (by omega : 0 ≤ x.num) (by omega : 0 ≤ y.num); omega
    have h24 := QRat.mul_le_mul_of_nonneg_right (by decide : QRat.ofNat 2 ≤ QRat.ofNat 4) hnn_ab
    have ha1 := QRat.mul_assoc_eqv (QRat.ofNat 2) (u.normSq + v.normSq) (u - v).normSq
    have ha2 := QRat.mul_assoc_eqv (QRat.ofNat 4) (u.normSq + v.normSq) (u - v).normSq
    exact QRat.le_of_eqv_left (QRat.eqv_trans heq ha1) (QRat.le_of_eqv_right h24 (QRat.eqv_symm ha2))
  exact QRat.le_trans h2 hre

/-- Reusable exact-rational `|u|² - |v|²` bound: if `|u|² ≤ M`, `|v|² ≤ M`, `E² |u - v|² ≤ D`,
    and `8 * M * D ≤ C * C`, then `E * (|u|² - |v|²) ≤ C`! -/
private theorem normSq_sub_le_of_diff_bound {E M D C : Nat} {u v : GaussRat}
    (hu : u.normSq ≤ QRat.ofNat M) (hv : v.normSq ≤ QRat.ofNat M)
    (hdiff : QRat.ofNat (E * E) * (u - v).normSq ≤ QRat.ofNat D)
    (hC : 8 * M * D ≤ C * C) :
    QRat.ofNat E * (u.normSq - v.normSq) ≤ QRat.ofNat C := by
  have hsum_uv : u.normSq + v.normSq ≤ QRat.ofNat (2 * M) :=
    QRat.le_of_eqv_right (QRat.add_le_add hu hv) (by
      unfold QRat.eqv QRat.ofNat
      change ((M : Int) * 1 + (M : Int) * 1) * 1 = ((2 * M : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind)
  have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) (normSq_diff_sq_le u v)
  have h2 := QRat.mul_le_mul_of_nonneg_right
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 4) hsum_uv)
    (GaussRat.normSq_nonneg (u - v))
  have h3 := QRat.le_trans h1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) h2)
  have hre1 : (QRat.ofNat E * (u.normSq - v.normSq)) * (QRat.ofNat E * (u.normSq - v.normSq)) ≈q
      QRat.ofNat (E * E) * ((u.normSq - v.normSq) * (u.normSq - v.normSq)) := by
    unfold QRat.eqv QRat.ofNat; let d := u.normSq - v.normSq
    change (((E : Int) * d.num) * ((E : Int) * d.num)) * ((1 * (d.den * d.den) : Nat) : Int) =
      (((E * E : Nat) : Int) * (d.num * d.num)) * (((1 * d.den) * (1 * d.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hre2 : QRat.ofNat (E * E) * (QRat.ofNat 4 * QRat.ofNat (2 * M) * (u - v).normSq) ≈q
      QRat.ofNat (8 * M) * (QRat.ofNat (E * E) * (u - v).normSq) := by
    unfold QRat.eqv QRat.ofNat; let W := (u - v).normSq
    change (((E * E : Nat) : Int) * ((4 * ((2 * M : Nat) : Int)) * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
      (((8 * M : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) * ((1 * ((1 * 1) * W.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have h4 := QRat.le_trans (QRat.le_of_eqv_left hre1 (QRat.le_of_eqv_right h3 hre2))
    (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (8 * M)) hdiff)
  have h5 : QRat.ofNat (8 * M) * QRat.ofNat D ≤ QRat.ofNat C * QRat.ofNat C := by
    unfold QRat.ofNat
    change (((8 * M : Nat) : Int) * (D : Int)) * ((1 * 1 : Nat) : Int) ≤ ((C : Int) * (C : Int)) * ((1 * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hi := Int.ofNat_le.mpr hC; simp only [Int.natCast_mul] at hi; grind
  exact QRat.le_trans (le_qAbs _) (qrat_le_of_sq_le (qAbs_nonneg _) (qrat_ofNat_nonneg C)
    (QRat.le_of_eqv_left (qAbs_sq_eqv _) (QRat.le_trans h4 h5)))

/-- Reusable real-scalar factor out of `(⟨a, 0⟩ * z₁ * (⟨b, 0⟩ * z₂).conj).re ≈q (a * b) * (z₁ * z₂.conj).re`. -/
private theorem ofReal_mul_conj_re (a b : QRat) (z₁ z₂ : GaussRat) :
    (⟨a, QRat.zero⟩ * z₁ * (⟨b, QRat.zero⟩ * z₂).conj).re ≈q (a * b) * (z₁ * z₂.conj).re := by
  have hc := GaussRat.conj_mul_eqv ⟨b, QRat.zero⟩ z₂
  have hbc : (⟨b, QRat.zero⟩ : GaussRat).conj ≈g ⟨b, QRat.zero⟩ := by
    constructor
    · exact QRat.eqv_refl b
    · simp only [GaussRat.conj, QRat.zero, QRat.eqv]; decide
  have s1 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (⟨a, QRat.zero⟩ * z₁))
    (GaussRat.eqv_trans hc (GaussRat.eqv_mul_congr hbc (GaussRat.eqv_refl z₂.conj)))
  have s2 : (⟨a, QRat.zero⟩ * z₁) * (⟨b, QRat.zero⟩ * z₂.conj) ≈g (⟨a, QRat.zero⟩ * ⟨b, QRat.zero⟩) * (z₁ * z₂.conj) := by
    have a1 := GaussRat.mul_assoc_eqv ⟨a, QRat.zero⟩ z₁ (⟨b, QRat.zero⟩ * z₂.conj)
    have a2 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (⟨a, QRat.zero⟩ : GaussRat)) (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv z₁ ⟨b, QRat.zero⟩ z₂.conj))
    have a3 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (⟨a, QRat.zero⟩ : GaussRat)) (GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv z₁ ⟨b, QRat.zero⟩) (GaussRat.eqv_refl z₂.conj))
    have a4 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (⟨a, QRat.zero⟩ : GaussRat)) (GaussRat.mul_assoc_eqv ⟨b, QRat.zero⟩ z₁ z₂.conj)
    have a5 := GaussRat.eqv_symm (GaussRat.mul_assoc_eqv ⟨a, QRat.zero⟩ ⟨b, QRat.zero⟩ (z₁ * z₂.conj))
    exact GaussRat.eqv_trans a1 (GaussRat.eqv_trans a2 (GaussRat.eqv_trans a3 (GaussRat.eqv_trans a4 a5)))
  have hab : (⟨a, QRat.zero⟩ : GaussRat) * ⟨b, QRat.zero⟩ ≈g ⟨a * b, QRat.zero⟩ := by
    constructor
    · unfold QRat.zero QRat.eqv
      change ((a.num * b.num) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((a.den * b.den : Nat) : Int)) * ((a.den * b.den : Nat) : Int) =
        (a.num * b.num) * (((a.den * b.den) * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    · unfold QRat.zero QRat.eqv
      change ((a.num * 0) * ((1 * b.den : Nat) : Int) + (0 * b.num) * ((a.den * 1 : Nat) : Int)) * 1 =
        0 * (((a.den * 1) * (1 * b.den) : Nat) : Int); grind
  have s3 := (GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 (GaussRat.eqv_mul_congr hab (GaussRat.eqv_refl (z₁ * z₂.conj))))).1
  have s4 : (⟨a * b, QRat.zero⟩ * (z₁ * z₂.conj)).re ≈q (a * b) * (z₁ * z₂.conj).re := by
    let p := a * b; let w := z₁ * z₂.conj
    unfold QRat.zero QRat.eqv
    change ((p.num * w.re.num) * ((1 * w.im.den : Nat) : Int) - (0 * w.im.num) * ((p.den * w.re.den : Nat) : Int)) * ((p.den * w.re.den : Nat) : Int) =
      (p.num * w.re.num) * (((p.den * w.re.den) * (1 * w.im.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.eqv_trans s3 s4

private theorem natSum_eq_fset_sum {α : Type} (A : FSet α) (f : α → Nat) :
    natSum A.elems f = A.sum f := by
  unfold FSet.sum
  have aux : ∀ l : List α, natSum l f = (l.map f).sum := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih => simp [natSum, ih]
  exact aux A.elems

private theorem fset_sum_prod {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : FSet α) (B : FSet β) (f : α × β → Nat) :
    (FSet.prod A B).sum f = A.sum (fun a => B.sum (fun b => f (a, b))) := by
  let raw := A.elems.flatMap (fun a => B.elems.map (fun b => (a, b)))
  have hnd_raw : raw.Nodup := by
    have aux : ∀ la : List α, la.Nodup → (la.flatMap (fun a => B.elems.map (fun b => (a, b)))).Nodup := by
      intro la hnd; induction la with
      | nil => simp
      | cons a as ih =>
        have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd', ?_⟩
        · exact B.nodup.map (f := fun b => (a, b)) (fun _ _ hne heq => hne (congrArg Prod.snd heq))
        · intro x hx y hy heq; subst heq
          rw [List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx
          rw [List.mem_flatMap] at hy; obtain ⟨a', ha', hm⟩ := hy
          rw [List.mem_map] at hm; obtain ⟨b', _, he⟩ := hm
          have : a' = a := congrArg Prod.fst he; subst this; exact hna ha'
    exact aux A.elems A.nodup
  have hperm : (FSet.prod A B).elems.Perm raw := by
    rw [List.perm_ext_iff_of_nodup (FSet.prod A B).nodup hnd_raw]
    intro p
    have h1 : p ∈ (FSet.prod A B).elems ↔ p.1 ∈ A.elems ∧ p.2 ∈ B.elems := FSet.mem_prod
    have h2 : p ∈ raw ↔ p.1 ∈ A.elems ∧ p.2 ∈ B.elems := by
      dsimp only [raw]; rw [List.mem_flatMap]
      constructor
      · rintro ⟨a, ha, hm⟩; rw [List.mem_map] at hm; obtain ⟨b, hb, rfl⟩ := hm; exact ⟨ha, hb⟩
      · rintro ⟨ha, hb⟩; exact ⟨p.1, ha, List.mem_map.mpr ⟨p.2, hb, rfl⟩⟩
    exact h1.trans h2.symm
  have hperm_sum : ∀ {l₁ l₂ : List Nat}, l₁.Perm l₂ → l₁.sum = l₂.sum := by
    intro l₁ l₂ hp; induction hp with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap _ _ _ => simp; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hsum_perm : ((FSet.prod A B).elems.map f).sum = (raw.map f).sum := hperm_sum (hperm.map f)
  unfold FSet.sum; rw [hsum_perm]
  have aux : ∀ la : List α, ((la.flatMap (fun a => B.elems.map (fun b => (a, b)))).map f).sum =
      (la.map (fun a => (B.elems.map (fun b => f (a, b))).sum)).sum := by
    intro la; induction la with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
      congr 1; simp [List.map_map]; rfl
  exact aux A.elems

private theorem rSum_indicator_lt (k B : Nat) :
    rSum (List.range k) (fun u => if u < B then QRat.one else QRat.zero) ≈q QRat.ofNat (min k B) := by
  induction k with
  | zero => simp [rSum, QRat.ofNat]; decide
  | succ m ihm =>
    rw [List.range_succ]
    have ha := rSum_append (List.range m) [m] (fun u => if u < B then QRat.one else QRat.zero)
    have hcomb := QRat.eqv_trans ha (QRat.eqv_add_congr ihm (QRat.add_zero_eqv _))
    by_cases hm : m < B
    · simp only [hm, ite_true] at hcomb ⊢
      have e1 : min m B = m := by omega
      have e2 : min (m + 1) B = m + 1 := by omega
      rw [e1] at hcomb; rw [e2]
      exact QRat.eqv_trans hcomb (by
        unfold QRat.eqv QRat.ofNat QRat.one
        change ((m : Int) * 1 + 1 * 1) * 1 = ((m + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_add, Int.natCast_one, Int.natCast_mul]; omega)
    · simp only [hm, ite_false] at hcomb ⊢
      have e1 : min m B = B := by omega
      have e2 : min (m + 1) B = B := by omega
      rw [e1] at hcomb; rw [e2]
      exact QRat.eqv_trans hcomb (QRat.add_zero_eqv _)

/-- Helper: exact pointwise `|dft (conv g) r|² - |dft g r|⁴ ≤ 4 P⁴ / E`. -/
private theorem u2_dft_conv_diff_bound {P E : Nat} (hP : 3 ≤ P) (R : RatRootOfUnity P E)
    (g : Nat → QRat) (hg : ∀ x, x < P → qAbs (g x) ≤ QRat.one)
    (conv : Nat → QRat) (hconv_def : ∀ s, conv s = rSum (List.range P) (fun x => g x * g (subMod P s x)))
    (hconv_bd : ∀ s, s < P → (ofReal conv s).normSq ≤ QRat.ofNat (P * P))
    (r : Nat) :
    QRat.ofNat E * ((dft R.ω P (ofReal conv) r).normSq -
      (dft R.ω P (ofReal g) r).normSq * (dft R.ω P (ofReal g) r).normSq) ≤ QRat.ofNat (4 * P ^ 4) := by
  have hPpos : 0 < P := by omega
  let u := dft R.ω P (ofReal conv) r
  let v := dft R.ω P (ofReal g) r * dft R.ω P (ofReal g) r
  have hv_norm : v.normSq ≈q (dft R.ω P (ofReal g) r).normSq * (dft R.ω P (ofReal g) r).normSq :=
    normSq_mul _ _
  have hu_exp : u ≈g gSum (List.range P) (fun x => gSum (List.range P) (fun z =>
      ofReal (fun _ => g x * g z) 0 * χ R.ω P (r * (x + z)))) := by
    have hconv_g : ∀ s : Nat, ofReal conv s ≈g gSum (List.range P) (fun x => ofReal (fun _ => g x * g (subMod P s x)) 0) := by
      intro s
      have hre := QRat.eqv_symm (gSum_re_eqv (List.range P) (fun x => ofReal (fun _ => g x * g (subMod P s x)) 0))
      have him : ∀ l : List Nat, (gSum l (fun x => ofReal (fun _ => g x * g (subMod P s x)) 0)).im ≈q QRat.zero := by
        intro l; induction l with
        | nil => exact QRat.eqv_refl _
        | cons a as ih => simp only [gSum, ofReal]; exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) (QRat.zero_add_eqv _)
      have hre' : (ofReal conv s).re ≈q (gSum (List.range P) (fun x => ofReal (fun _ => g x * g (subMod P s x)) 0)).re := by
        unfold ofReal; rw [hconv_def s]; exact hre
      exact ⟨hre', QRat.eqv_symm (him (List.range P))⟩
    have s1 := gSum_eqv_congr (List.range P) fun s _ =>
      GaussRat.eqv_trans (GaussRat.eqv_mul_congr (hconv_g s) (GaussRat.eqv_refl _))
        (GaussRat.eqv_symm (gSum_mul_right (List.range P) _ (χ R.ω P (r * s))))
    have hgswap : ∀ (la lb : List Nat) (F : Nat → Nat → GaussRat),
        gSum la (fun a => gSum lb (fun b => F a b)) ≈g gSum lb (fun b => gSum la (fun a => F a b)) := by
      intro la; induction la with
      | nil =>
        intro lb F; simp only [gSum]; induction lb with
        | nil => exact GaussRat.eqv_refl _
        | cons b bs ihb => simp only [gSum]; exact GaussRat.eqv_trans ihb (GaussRat.eqv_symm (GaussRat.zero_add_eqv _))
      | cons a as iha =>
        intro lb F; simp only [gSum]
        exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (iha lb F))
          (GaussRat.eqv_symm (gSum_add lb (fun b => F a b) (fun b => gSum as (fun a' => F a' b))))
    have s2 := hgswap (List.range P) (List.range P) (fun s x => ofReal (fun _ => g x * g (subMod P s x)) 0 * χ R.ω P (r * s))
    have s3 : gSum (List.range P) (fun x => gSum (List.range P) (fun s => ofReal (fun _ => g x * g (subMod P s x)) 0 * χ R.ω P (r * s))) ≈g
        gSum (List.range P) (fun x => gSum (List.range P) (fun z => ofReal (fun _ => g x * g z) 0 * χ R.ω P (r * (x + z)))) := by
      apply gSum_eqv_congr (List.range P); intro x _
      have hgsh := GaussRat.eqv_symm (gSum_shift_range hPpos x (fun s => ofReal (fun _ => g x * g (subMod P s x)) 0 * χ R.ω P (r * s)))
      refine GaussRat.eqv_trans hgsh (gSum_eqv_congr (List.range P) fun z hz => ?_)
      have hcan : subMod P ((z + x) % P) x = z := subMod_addMod_cancel hPpos (List.mem_range.mp hz) x
      have hχ : χ R.ω P (r * ((z + x) % P)) = χ R.ω P (r * (x + z)) := by
        unfold χ; rw [Nat.mul_mod_mod]; congr 2; rw [Nat.add_comm]
      rw [hcan, hχ]; exact GaussRat.eqv_refl _
    exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
  have hv_exp : v ≈g gSum (List.range P) (fun x => gSum (List.range P) (fun z =>
      ofReal (fun _ => g x * g z) 0 * (χ R.ω P (r * x) * χ R.ω P (r * z)))) := by
    have s1 := GaussRat.eqv_symm (gSum_mul_right (List.range P)
      (fun x => ofReal g x * χ R.ω P (r * x)) (gSum (List.range P) (fun z => ofReal g z * χ R.ω P (r * z))))
    have s2 := gSum_eqv_congr (List.range P) fun x _ =>
      GaussRat.eqv_symm (gSum_mul_left (List.range P) (ofReal g x * χ R.ω P (r * x))
        (fun z => ofReal g z * χ R.ω P (r * z)))
    have s3 := gSum_eqv_congr (List.range P) fun x _ => gSum_eqv_congr (List.range P) fun z _ => by
      have hrearr : (ofReal g x * χ R.ω P (r * x)) * (ofReal g z * χ R.ω P (r * z)) ≈g
          (ofReal g x * ofReal g z) * (χ R.ω P (r * x) * χ R.ω P (r * z)) := by
        have a1 := GaussRat.mul_assoc_eqv (ofReal g x) (χ R.ω P (r * x)) (ofReal g z * χ R.ω P (r * z))
        have a2 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (ofReal g x))
          (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv (χ R.ω P (r * x)) (ofReal g z) (χ R.ω P (r * z))))
        have a3 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (ofReal g x))
          (GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv (χ R.ω P (r * x)) (ofReal g z)) (GaussRat.eqv_refl (χ R.ω P (r * z))))
        have a4 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (ofReal g x))
          (GaussRat.mul_assoc_eqv (ofReal g z) (χ R.ω P (r * x)) (χ R.ω P (r * z)))
        have a5 := GaussRat.eqv_symm (GaussRat.mul_assoc_eqv (ofReal g x) (ofReal g z) (χ R.ω P (r * x) * χ R.ω P (r * z)))
        exact GaussRat.eqv_trans a1 (GaussRat.eqv_trans a2 (GaussRat.eqv_trans a3 (GaussRat.eqv_trans a4 a5)))
      have hprod : ofReal g x * ofReal g z ≈g ofReal (fun _ => g x * g z) 0 := by
        unfold ofReal; constructor
        · unfold QRat.zero QRat.eqv; let a := g x; let b := g z
          change ((a.num * b.num) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((a.den * b.den : Nat) : Int)) * ((a.den * b.den : Nat) : Int) =
            (a.num * b.num) * (((a.den * b.den) * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        · unfold QRat.zero QRat.eqv; let a := g x; let b := g z
          change ((a.num * 0) * ((1 * b.den : Nat) : Int) + (0 * b.num) * ((a.den * 1 : Nat) : Int)) * 1 =
            0 * (((a.den * 1) * (1 * b.den) : Nat) : Int); grind
      exact GaussRat.eqv_trans hrearr (GaussRat.eqv_mul_congr hprod (GaussRat.eqv_refl _))
    exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
  have hdiff_norm : QRat.ofNat (E * E) * (u - v).normSq ≤ QRat.ofNat (P ^ 4) := by
    have hsub : u - v ≈g gSum (List.range P) (fun x => gSum (List.range P) (fun z =>
        ofReal (fun _ => g x * g z) 0 * (χ R.ω P (r * (x + z)) - χ R.ω P (r * x) * χ R.ω P (r * z)))) := by
      have s1 := GaussRat.eqv_sub_congr hu_exp hv_exp
      have s2 := GaussRat.eqv_symm (gSum_sub (List.range P)
        (fun x => gSum (List.range P) (fun z => ofReal (fun _ => g x * g z) 0 * χ R.ω P (r * (x + z))))
        (fun x => gSum (List.range P) (fun z => ofReal (fun _ => g x * g z) 0 * (χ R.ω P (r * x) * χ R.ω P (r * z)))))
      have s3 := gSum_eqv_congr (List.range P) fun x _ =>
        GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_sub (List.range P)
          (fun z => ofReal (fun _ => g x * g z) 0 * χ R.ω P (r * (x + z)))
          (fun z => ofReal (fun _ => g x * g z) 0 * (χ R.ω P (r * x) * χ R.ω P (r * z)))))
          (gSum_eqv_congr (List.range P) fun z _ => GaussRat.eqv_symm (GaussRat.mul_sub_eqv _ _ _))
      exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
    have hcs1 := normSq_gSum_le_rSum (List.range P) (fun x => gSum (List.range P) (fun z =>
        ofReal (fun _ => g x * g z) 0 * (χ R.ω P (r * (x + z)) - χ R.ω P (r * x) * χ R.ω P (r * z))))
    rw [List.length_range] at hcs1
    have hterm : ∀ x ∈ List.range P,
        (gSum (List.range P) (fun z => ofReal (fun _ => g x * g z) 0 *
          (χ R.ω P (r * (x + z)) - χ R.ω P (r * x) * χ R.ω P (r * z)))).normSq ≤
        QRat.ofNat (P * P) * (R.ω.pow P - GaussRat.one).normSq := by
      intro x hx
      have hcs2 := normSq_gSum_le_rSum (List.range P) (fun z => ofReal (fun _ => g x * g z) 0 *
        (χ R.ω P (r * (x + z)) - χ R.ω P (r * x) * χ R.ω P (r * z)))
      rw [List.length_range] at hcs2
      have ht : ∀ z ∈ List.range P, (ofReal (fun _ => g x * g z) 0 *
          (χ R.ω P (r * (x + z)) - χ R.ω P (r * x) * χ R.ω P (r * z))).normSq ≤
          (R.ω.pow P - GaussRat.one).normSq := by
        intro z hz
        have hm := normSq_mul (ofReal (fun _ => g x * g z) 0)
          (χ R.ω P (r * (x + z)) - χ R.ω P (r * x) * χ R.ω P (r * z))
        have hgx_gz : (ofReal (fun _ => g x * g z) 0).normSq ≤ QRat.one := by
          have hab := qAbs_mul_le_one (hg x (List.mem_range.mp hx)) (hg z (List.mem_range.mp hz))
          have hsq : (g x * g z) * (g x * g z) ≤ QRat.one :=
            QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv _))
              (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) hab) (by decide : QRat.one * QRat.one ≈q QRat.one))
          have hof : (ofReal (fun _ => g x * g z) 0).normSq ≈q (g x * g z) * (g x * g z) := by
            unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let c := g x * g z
            change ((c.num * c.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((c.den * c.den : Nat) : Int)) * ((c.den * c.den : Nat) : Int) =
              (c.num * c.num) * (((c.den * c.den) * (1 * 1) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          exact QRat.le_of_eqv_left hof hsq
        have hχ_bd : (χ R.ω P (r * (x + z)) - χ R.ω P (r * x) * χ R.ω P (r * z)).normSq ≤
            (R.ω.pow P - GaussRat.one).normSq := by
          have hdist : r * (x + z) = r * x + r * z := Nat.mul_add r x z
          rw [hdist]; exact χ_add_approx R.unit P (by omega) (r * x) (r * z)
        have h1 := QRat.mul_le_mul_of_nonneg_right hgx_gz
          (GaussRat.normSq_nonneg (χ R.ω P (r * (x + z)) - χ R.ω P (r * x) * χ R.ω P (r * z)))
        exact QRat.le_trans (QRat.le_of_eqv_left hm (QRat.le_of_eqv_right h1 (QRat.one_mul_eqv _))) hχ_bd
      have hsum := rSum_le_of_le_const (List.range P) ht
      rw [List.length_range] at hsum
      have hcomb := QRat.le_trans hcs2 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
      have hre : QRat.ofNat P * (QRat.ofNat P * (R.ω.pow P - GaussRat.one).normSq) ≈q
          QRat.ofNat (P * P) * (R.ω.pow P - GaussRat.one).normSq := by
        unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
        change ((P : Int) * ((P : Int) * W.num)) * ((1 * W.den : Nat) : Int) =
          (((P * P : Nat) : Int) * W.num) * ((1 * (1 * W.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right hcomb hre
    have hsum := rSum_le_of_le_const (List.range P) hterm
    rw [List.length_range] at hsum
    have hbd := QRat.le_trans (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsub) hcs1)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hbd
    have hre : QRat.ofNat (E * E) * (QRat.ofNat P * (QRat.ofNat P * (QRat.ofNat (P * P) * (R.ω.pow P - GaussRat.one).normSq))) ≈q
        QRat.ofNat (P ^ 4) * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
      have hp4 : P ^ 4 = P * P * (P * P) := by simp [Nat.pow_succ]; grind
      rw [hp4]; unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
      change (((E * E : Nat) : Int) * ((P : Int) * ((P : Int) * (((P * P : Nat) : Int) * W.num)))) * ((1 * (1 * W.den) : Nat) : Int) =
        (((P * P * (P * P) : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * (1 * (1 * W.den))) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_trans (QRat.le_of_eqv_right hmul hre)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P ^ 4)) R.pow_P_close) (QRat.mul_one_eqv _))
  have hu_le : u.normSq ≤ QRat.ofNat (P ^ 4) := by
    have hcs := normSq_gSum_le_rSum (List.range P) (fun s => ofReal conv s * χ R.ω P (r * s))
    rw [List.length_range] at hcs
    have ht : ∀ s ∈ List.range P, (ofReal conv s * χ R.ω P (r * s)).normSq ≤ QRat.ofNat (P * P) := by
      intro s hs
      have hm := normSq_mul (ofReal conv s) (χ R.ω P (r * s))
      have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P (r * s))) (QRat.mul_one_eqv _))
      exact QRat.le_of_eqv_left h1 (hconv_bd s (List.mem_range.mp hs))
    have hsum := rSum_le_of_le_const (List.range P) ht
    rw [List.length_range] at hsum
    have hcomb := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
    have hp4 : P ^ 4 = P * (P * (P * P)) := by simp [Nat.pow_succ]; grind
    rw [hp4]
    exact QRat.le_of_eqv_right hcomb (by
      unfold QRat.eqv QRat.ofNat
      change ((P : Int) * ((P : Int) * ((P * P : Nat) : Int))) * 1 = ((P * (P * (P * P)) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind)
  have hv_le : v.normSq ≤ QRat.ofNat (P ^ 4) := by
    have hg_dft : (dft R.ω P (ofReal g) r).normSq ≤ QRat.ofNat (P * P) := by
      have hcs := normSq_gSum_le_rSum (List.range P) (fun x => ofReal g x * χ R.ω P (r * x))
      rw [List.length_range] at hcs
      have ht : ∀ x ∈ List.range P, (ofReal g x * χ R.ω P (r * x)).normSq ≤ QRat.one := by
        intro x hx
        have hm := normSq_mul (ofReal g x) (χ R.ω P (r * x))
        have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P (r * x))) (QRat.mul_one_eqv _))
        have hgx : (ofReal g x).normSq ≤ QRat.one := by
          have hab := hg x (List.mem_range.mp hx)
          have hsq : g x * g x ≤ QRat.one :=
            QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv _))
              (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) hab) (by decide : QRat.one * QRat.one ≈q QRat.one))
          have hof : (ofReal g x).normSq ≈q g x * g x := by
            unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let c := g x
            change ((c.num * c.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((c.den * c.den : Nat) : Int)) * ((c.den * c.den : Nat) : Int) =
              (c.num * c.num) * (((c.den * c.den) * (1 * 1) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          exact QRat.le_of_eqv_left hof hsq
        exact QRat.le_of_eqv_left h1 hgx
      have hsum := rSum_le_of_le_const (List.range P) ht
      rw [List.length_range] at hsum
      have hcomb := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
      exact QRat.le_of_eqv_right hcomb (by
        unfold QRat.eqv QRat.ofNat QRat.one
        change ((P : Int) * ((P : Int) * 1)) * 1 = ((P * P : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind)
    have hsq := qrat_sq_le_sq (GaussRat.normSq_nonneg _) hg_dft
    have hp4 : P ^ 4 = (P * P) * (P * P) := by simp [Nat.pow_succ]; grind
    rw [hp4]
    exact QRat.le_of_eqv_left hv_norm (QRat.le_of_eqv_right hsq (by
      unfold QRat.eqv QRat.ofNat
      change (((P * P : Nat) : Int) * ((P * P : Nat) : Int)) * 1 = (((P * P) * (P * P) : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind))
  have hpos_or : QRat.ofNat E * (u.normSq - v.normSq) ≤ QRat.ofNat (4 * P ^ 4) :=
    normSq_sub_le_of_diff_bound hu_le hv_le hdiff_norm (by grind)
  exact QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_sub_congr (QRat.eqv_refl _) (QRat.eqv_symm hv_norm))) hpos_or

/-- **Exact-Rational `U²` vs 4th DFT Moment Bound (`u2_le_dft4_approx`):**
    For `3 ≤ P`, `1 ≤ E`, `R : RatRootOfUnity P E`, and real `g : Nat → QRat` with `|g x| ≤ 1`:
    `E * (P * U2Raw P g - ∑_{r < P} |dft (ofReal g) r|⁴) ≤ 32 * P^7 * 5^P`! -/
theorem u2_le_dft4_approx {P E : Nat} (hP : 3 ≤ P) (hE : 1 ≤ E) (R : RatRootOfUnity P E)
    (g : Nat → QRat) (hg : ∀ x, x < P → qAbs (g x) ≤ QRat.one) :
    QRat.ofNat E * (QRat.ofNat P * U2Raw P g -
      rSum (List.range P) (fun r => (dft R.ω P (ofReal g) r).normSq * (dft R.ω P (ofReal g) r).normSq)) ≤
    QRat.ofNat (32 * P ^ 7 * 5 ^ P) := by
  have hPpos : 0 < P := by omega
  let conv : Nat → QRat := fun s => rSum (List.range P) (fun x => g x * g (subMod P s x))
  have hconv_bd : ∀ s, s < P → (ofReal conv s).normSq ≤ QRat.ofNat (P * P) := by
    intro s _
    have hc := rSum_mul_sq_le_of_unit (List.range P) g (fun x => g (subMod P s x))
      (fun x hx => hg x (List.mem_range.mp hx))
    rw [List.length_range] at hc
    have hterm : ∀ x ∈ List.range P, g (subMod P s x) * g (subMod P s x) ≤ QRat.one := by
      intro x _
      have ha := hg (subMod P s x) (subMod_lt hPpos s x)
      have h1 := qAbs_sq_eqv (g (subMod P s x))
      have h2 := qrat_sq_le_sq (qAbs_nonneg _) ha
      exact QRat.le_of_eqv_left (QRat.eqv_symm h1) (QRat.le_of_eqv_right h2 (by decide))
    have hsum := rSum_le_of_le_const (List.range P) hterm
    rw [List.length_range] at hsum
    have hcs := QRat.le_trans hc (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
    have hof : (ofReal conv s).normSq ≈q conv s * conv s := by
      unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let c := conv s
      change ((c.num * c.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((c.den * c.den : Nat) : Int)) * ((c.den * c.den : Nat) : Int) =
        (c.num * c.num) * (((c.den * c.den) * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hP2 : QRat.ofNat P * (QRat.ofNat P * QRat.one) ≈q QRat.ofNat (P * P) := by
      unfold QRat.eqv QRat.ofNat QRat.one
      change ((P : Int) * ((P : Int) * 1)) * 1 = ((P * P : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left hof (QRat.le_of_eqv_right hcs hP2)
  have hconv_u2 : rSum (List.range P) (fun s => (ofReal conv s).normSq) ≈q U2Raw P g := by
    have h1 := rSum_eqv_congr (List.range P) fun s _ => by
      have hof : (ofReal conv s).normSq ≈q conv s * conv s := by
        unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let c := conv s
        change ((c.num * c.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((c.den * c.den : Nat) : Int)) * ((c.den * c.den : Nat) : Int) =
          (c.num * c.num) * (((c.den * c.den) * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans hof (rSum_sq_expand (List.range P) (fun x => g x * g (subMod P s x)))
    have sw1 := rSum_swap (List.range P) (List.range P) (fun s x =>
      rSum (List.range P) (fun y => (g x * g (subMod P s x)) * (g y * g (subMod P s y))))
    have sw2 := rSum_eqv_congr (List.range P) fun x _ => rSum_swap (List.range P) (List.range P)
      (fun s y => (g x * g (subMod P s x)) * (g y * g (subMod P s y)))
    have hre : ∀ x ∈ List.range P,
        rSum (List.range P) (fun y => rSum (List.range P) (fun s => (g x * g (subMod P s x)) * (g y * g (subMod P s y)))) ≈q
        rSum (List.range P) (fun h₁ => rSum (List.range P) (fun h₂ =>
          g x * g ((x + h₁) % P) * g ((x + h₂) % P) * g ((x + h₁ + h₂) % P))) := by
      intro x _
      have hy := QRat.eqv_symm (rSum_shift_range hPpos x (fun y =>
        rSum (List.range P) (fun s => (g x * g (subMod P s x)) * (g y * g (subMod P s y)))))
      refine QRat.eqv_trans hy (rSum_eqv_congr (List.range P) fun h₁ _ => ?_)
      have hcomm1 : (h₁ + x) % P = (x + h₁) % P := by rw [Nat.add_comm]
      have hs := QRat.eqv_symm (rSum_shift_range hPpos (x + ((x + h₁) % P)) (fun s =>
        (g x * g (subMod P s x)) * (g ((h₁ + x) % P) * g (subMod P s ((h₁ + x) % P)))))
      refine QRat.eqv_trans hs (rSum_eqv_congr (List.range P) fun h₂ _ => ?_)
      rw [hcomm1]
      have e1 : subMod P ((h₂ + (x + (x + h₁) % P)) % P) ((x + h₁) % P) = (x + h₂) % P := by
        have h := subMod_addMod_cancel hPpos (Nat.mod_lt (x + h₂) hPpos) ((x + h₁) % P)
        have ha : addMod P ((x + h₂) % P) ((x + h₁) % P) = (h₂ + (x + (x + h₁) % P)) % P := by
          unfold addMod; rw [Nat.mod_add_mod]; congr 1; omega
        rw [ha] at h; exact h
      have e2 : subMod P ((h₂ + (x + (x + h₁) % P)) % P) x = (x + h₁ + h₂) % P := by
        have h := subMod_addMod_cancel hPpos (Nat.mod_lt (x + h₁ + h₂) hPpos) x
        have ha : addMod P ((x + h₁ + h₂) % P) x = (h₂ + (x + (x + h₁) % P)) % P := by
          unfold addMod
          calc ((x + h₁ + h₂) % P + x) % P = (x + h₁ + h₂ + x) % P := by rw [Nat.mod_add_mod]
            _ = (h₂ + x + (x + h₁)) % P := by congr 1; omega
            _ = (h₂ + x + (x + h₁) % P) % P := (Nat.add_mod_mod _ _ _).symm
            _ = (h₂ + (x + (x + h₁) % P)) % P := by congr 1; omega
        rw [ha] at h; exact h
      rw [e1, e2]
      let a := g x; let b := g ((x + h₁) % P); let c := g ((x + h₂) % P); let e := g ((x + h₁ + h₂) % P)
      unfold QRat.eqv
      change ((a.num * e.num) * (b.num * c.num)) * ((((a.den * b.den) * c.den) * e.den : Nat) : Int) =
        (((a.num * b.num) * c.num) * e.num) * (((a.den * e.den) * (b.den * c.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans h1 (QRat.eqv_trans sw1 (QRat.eqv_trans sw2 (rSum_eqv_congr (List.range P) hre)))
  have hpars := (dft_parseval_approx hP hE R (ofReal conv) (qrat_ofNat_nonneg (P * P)) hconv_bd).2
  have hsum_diff := rSum_le_of_le_const (List.range P) (fun r _ => u2_dft_conv_diff_bound hP R g hg conv (fun _ => rfl) hconv_bd r)
  rw [List.length_range] at hsum_diff
  have hsum_eq : rSum (List.range P) (fun r => QRat.ofNat E * ((dft R.ω P (ofReal conv) r).normSq -
        (dft R.ω P (ofReal g) r).normSq * (dft R.ω P (ofReal g) r).normSq)) ≈q
      QRat.ofNat E * (rSum (List.range P) (fun r => (dft R.ω P (ofReal conv) r).normSq) -
        rSum (List.range P) (fun r => (dft R.ω P (ofReal g) r).normSq * (dft R.ω P (ofReal g) r).normSq)) :=
    QRat.eqv_trans (rSum_mul_left (List.range P) (QRat.ofNat E) _)
      (QRat.eqv_mul_congr (QRat.eqv_refl _) (rSum_sub (List.range P) _ _))
  have hpart2 := QRat.le_of_eqv_left (QRat.eqv_symm hsum_eq) hsum_diff
  have hadd := QRat.add_le_add hpars hpart2
  have htel_lhs : QRat.ofNat E * (QRat.ofNat P * rSum (List.range P) (fun x => (ofReal conv x).normSq) -
        rSum (List.range P) (fun r => (dft R.ω P (ofReal conv) r).normSq)) +
      QRat.ofNat E * (rSum (List.range P) (fun r => (dft R.ω P (ofReal conv) r).normSq) -
        rSum (List.range P) (fun r => (dft R.ω P (ofReal g) r).normSq * (dft R.ω P (ofReal g) r).normSq)) ≈q
      QRat.ofNat E * (QRat.ofNat P * U2Raw P g -
        rSum (List.range P) (fun r => (dft R.ω P (ofReal g) r).normSq * (dft R.ω P (ofReal g) r).normSq)) := by
    have h1 := QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat E)
      (QRat.ofNat P * rSum (List.range P) (fun x => (ofReal conv x).normSq) -
        rSum (List.range P) (fun r => (dft R.ω P (ofReal conv) r).normSq))
      (rSum (List.range P) (fun r => (dft R.ω P (ofReal conv) r).normSq) -
        rSum (List.range P) (fun r => (dft R.ω P (ofReal g) r).normSq * (dft R.ω P (ofReal g) r).normSq)))
    have hcan : ∀ a b c : QRat, (a - b) + (b - c) ≈q a - c := by
      intro a b c; unfold QRat.eqv
      change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
          (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int) =
        (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans h1 (QRat.eqv_mul_congr (QRat.eqv_refl _)
      (QRat.eqv_trans (hcan _ _ _) (QRat.eqv_sub_congr (QRat.eqv_mul_congr (QRat.eqv_refl _) hconv_u2) (QRat.eqv_refl _))))
  have hrhs_le : QRat.ofNat (16 * P * P * P * P * P * 5 ^ P) * QRat.ofNat (P * P) +
      QRat.ofNat P * QRat.ofNat (4 * P ^ 4) ≤ QRat.ofNat (32 * P ^ 7 * 5 ^ P) := by
    unfold QRat.ofNat
    change ((((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) * ((P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int) +
        ((P : Int) * ((4 * P ^ 4 : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1 ≤
      ((32 * P ^ 7 * 5 ^ P : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hp7 : P * P * P * P * P * (P * P) = P ^ 7 := by simp [Nat.pow_succ]; grind
    have hle5 : 4 * (P * P ^ 4) ≤ 16 * P ^ 7 * 5 ^ P := by
      have h5 : 1 ≤ 5 ^ P := Nat.one_le_pow P 5 (by omega)
      have hp57 : P * P ^ 4 ≤ P ^ 7 := by
        have h1 : P * P ^ 4 = P ^ 5 := by rw [Nat.mul_comm]; rfl
        rw [h1]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 4 ≤ 16) hp57) h5
      grind
    have h1 : (16 : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) * ((5 ^ P : Nat) : Int) * ((P : Int) * (P : Int)) =
        (16 : Int) * ((P ^ 7 : Nat) : Int) * ((5 ^ P : Nat) : Int) := by
      have hp7i : ((P ^ 7 : Nat) : Int) = (P : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) * ((P : Int) * (P : Int)) := by
        rw [← hp7]; simp only [Int.natCast_mul]
      rw [hp7i]; grind
    have h2 : (P : Int) * ((4 : Int) * ((P ^ 4 : Nat) : Int)) ≤ (16 : Int) * ((P ^ 7 : Nat) : Int) * ((5 ^ P : Nat) : Int) := by
      have := Int.ofNat_le.mpr hle5; simp only [Int.natCast_mul] at this; grind
    grind
  exact QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_symm htel_lhs) hadd) hrhs_le

/-! ### Section 5: 2-CS + Parseval Phase-Graph Extraction (`u3_to_phase_graph`) -/

/-- Exact `argmax` on a nonempty list `l : List Nat` for a `QRat`-valued objective `v : Nat → QRat`. -/
def qArgmax (l : List Nat) (v : Nat → QRat) : Nat :=
  match l with
  | [] => 0
  | x :: xs =>
    xs.foldl (fun best y => if v best ≤ v y then y else best) x

theorem qArgmax_mem {l : List Nat} (hl : l ≠ []) (v : Nat → QRat) : qArgmax l v ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    unfold qArgmax
    have hgen : ∀ (m : List Nat) (init : Nat), (init ∈ x :: xs) → (∀ z ∈ m, z ∈ x :: xs) →
        m.foldl (fun best y => if v best ≤ v y then y else best) init ∈ x :: xs := by
      intro m; induction m with
      | nil => intro init hinit _; exact hinit
      | cons a as ih =>
        intro init hinit hm
        simp only [List.foldl]
        apply ih
        · split
          · exact hm a (by simp)
          · exact hinit
        · intro z hz; exact hm z (by simp [hz])
    exact hgen xs x (by simp) (fun z hz => by simp [hz])

theorem qArgmax_ge {l : List Nat} (v : Nat → QRat) :
    ∀ x ∈ l, v x ≤ v (qArgmax l v) := by
  cases l with
  | nil => intro x hx; simp at hx
  | cons a as =>
    unfold qArgmax
    have hgen : ∀ (m : List Nat) (init : Nat),
        v init ≤ v (m.foldl (fun best y => if v best ≤ v y then y else best) init) ∧
        ∀ z ∈ m, v z ≤ v (m.foldl (fun best y => if v best ≤ v y then y else best) init) := by
      intro m; induction m with
      | nil => intro init; exact ⟨QRat.le_refl _, fun _ h => by simp at h⟩
      | cons b bs ih =>
        intro init; simp only [List.foldl]
        by_cases hle : v init ≤ v b
        · simp only [hle, ite_true]
          have ⟨h1, h2⟩ := ih b
          refine ⟨QRat.le_trans hle h1, fun z hz => ?_⟩
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hzs
          · exact h1
          · exact h2 z hzs
        · simp only [hle, ite_false]
          have hgt : v b ≤ v init := by
            have := qrat_lt_of_not_le hle
            change (v b).num * ((v init).den : Int) < (v init).num * ((v b).den : Int) at this
            change (v b).num * ((v init).den : Int) ≤ (v init).num * ((v b).den : Int); omega
          have ⟨h1, h2⟩ := ih init
          refine ⟨h1, fun z hz => ?_⟩
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hzs
          · exact QRat.le_trans hgt h1
          · exact h2 z hzs
    have ⟨h0, hrest⟩ := hgen as a
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hxs
    · exact h0
    · exact hrest x hxs

/-- Generic `QRat` Cauchy–Schwarz on `List α`: `(∑ f(x) g(x))² ≤ (∑ f(x)²) (∑ g(x)²)`. -/
theorem rSum_cauchy_schwarz_gen {α : Type} (l : List α) (f g : α → QRat) :
    rSum l (fun x => f x * g x) * rSum l (fun x => f x * g x) ≤
    rSum l (fun x => f x * f x) * rSum l (fun x => g x * g x) := by
  -- Lagrange identity: `2 * (∑ f² ∑ g² - (∑ fg)²) = ∑_x ∑_y (f x g y - f y g x)² ≥ 0`!
  have hlag : rSum l (fun x => rSum l (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) ≈q
      QRat.ofInt 2 * (rSum l (fun x => f x * f x) * rSum l (fun x => g x * g x) -
        rSum l (fun x => f x * g x) * rSum l (fun x => f x * g x)) := by
    have hpt : ∀ x y : α, (f x * g y - f y * g x) * (f x * g y - f y * g x) ≈q
        (f x * f x) * (g y * g y) + (f y * f y) * (g x * g x) - QRat.ofInt 2 * ((f x * g x) * (f y * g y)) := by
      intro x y
      let a := f x; let b := g y; let c := f y; let d := g x
      unfold QRat.eqv QRat.ofInt
      change (((a.num * b.num) * ((c.den * d.den : Nat) : Int) - (c.num * d.num) * ((a.den * b.den : Nat) : Int)) *
          ((a.num * b.num) * ((c.den * d.den : Nat) : Int) - (c.num * d.num) * ((a.den * b.den : Nat) : Int))) *
          (((((a.den * a.den) * (b.den * b.den)) * ((c.den * c.den) * (d.den * d.den))) *
            (1 * ((a.den * d.den) * (c.den * b.den))) : Nat) : Int) =
        ((((a.num * a.num) * (b.num * b.num)) * (((c.den * c.den) * (d.den * d.den) : Nat) : Int) +
          ((c.num * c.num) * (d.num * d.num)) * (((a.den * a.den) * (b.den * b.den) : Nat) : Int)) *
          ((1 * ((a.den * d.den) * (c.den * b.den)) : Nat) : Int) -
          (2 * ((a.num * d.num) * (c.num * b.num))) *
          ((((a.den * a.den) * (b.den * b.den)) * ((c.den * c.den) * (d.den * d.den)) : Nat) : Int)) *
        ((((a.den * b.den) * (c.den * d.den)) * ((a.den * b.den) * (c.den * d.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have s1 := rSum_eqv_congr l fun x _ => rSum_eqv_congr l fun y _ => hpt x y
    have s2 := rSum_eqv_congr l fun x _ =>
      QRat.eqv_trans (rSum_sub l (fun y => (f x * f x) * (g y * g y) + (f y * f y) * (g x * g x))
        (fun y => QRat.ofInt 2 * ((f x * g x) * (f y * g y))))
        (QRat.eqv_sub_congr (rSum_add l (fun y => (f x * f x) * (g y * g y)) (fun y => (f y * f y) * (g x * g x))) (QRat.eqv_refl _))
    have s3 := QRat.eqv_trans
      (rSum_sub l (fun x => rSum l (fun y => (f x * f x) * (g y * g y)) + rSum l (fun y => (f y * f y) * (g x * g x)))
        (fun x => rSum l (fun y => QRat.ofInt 2 * ((f x * g x) * (f y * g y)))))
      (QRat.eqv_sub_congr
        (rSum_add l (fun x => rSum l (fun y => (f x * f x) * (g y * g y))) (fun x => rSum l (fun y => (f y * f y) * (g x * g x))))
        (QRat.eqv_refl _))
    have hprod : ∀ p q : α → QRat, rSum l (fun x => rSum l (fun y => p x * q y)) ≈q rSum l p * rSum l q := by
      intro p q
      have t1 := rSum_eqv_congr l fun x _ => rSum_mul_left l (p x) q
      have t2 := QRat.eqv_trans (rSum_eqv_congr l fun x _ => QRat.mul_comm_eqv (p x) (rSum l q))
        (rSum_mul_left l (rSum l q) p)
      exact QRat.eqv_trans t1 (QRat.eqv_trans t2 (QRat.mul_comm_eqv _ _))
    have tA := hprod (fun x => f x * f x) (fun y => g y * g y)
    have tB : rSum l (fun x => rSum l (fun y => (f y * f y) * (g x * g x))) ≈q
        rSum l (fun x => f x * f x) * rSum l (fun x => g x * g x) :=
      QRat.eqv_trans (rSum_swap l l (fun x y => (f y * f y) * (g x * g x)))
        (hprod (fun y => f y * f y) (fun x => g x * g x))
    have tC : rSum l (fun x => rSum l (fun y => QRat.ofInt 2 * ((f x * g x) * (f y * g y)))) ≈q
        QRat.ofInt 2 * (rSum l (fun x => f x * g x) * rSum l (fun x => f x * g x)) :=
      QRat.eqv_trans (rSum_eqv_congr l fun x _ => rSum_mul_left l (QRat.ofInt 2) _)
        (QRat.eqv_trans (rSum_mul_left l (QRat.ofInt 2) _)
          (QRat.eqv_mul_congr (QRat.eqv_refl _) (hprod (fun x => f x * g x) (fun y => f y * g y))))
    have hcomb := QRat.eqv_sub_congr (QRat.eqv_add_congr tA tB) tC
    have hfin : (rSum l (fun x => f x * f x) * rSum l (fun x => g x * g x) +
        rSum l (fun x => f x * f x) * rSum l (fun x => g x * g x)) -
        QRat.ofInt 2 * (rSum l (fun x => f x * g x) * rSum l (fun x => f x * g x)) ≈q
        QRat.ofInt 2 * (rSum l (fun x => f x * f x) * rSum l (fun x => g x * g x) -
          rSum l (fun x => f x * g x) * rSum l (fun x => f x * g x)) := by
      let U := rSum l (fun x => f x * f x) * rSum l (fun x => g x * g x)
      let V := rSum l (fun x => f x * g x) * rSum l (fun x => f x * g x)
      unfold QRat.eqv QRat.ofInt
      change ((U.num * (U.den : Int) + U.num * (U.den : Int)) * ((1 * V.den : Nat) : Int) -
          (2 * V.num) * ((U.den * U.den : Nat) : Int)) * ((1 * (U.den * V.den) : Nat) : Int) =
        (2 * (U.num * (V.den : Int) - V.num * (U.den : Int))) * (((U.den * U.den) * (1 * V.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans s3 (QRat.eqv_trans hcomb hfin)))
  have hnn : QRat.zero ≤ rSum l (fun x => rSum l (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) :=
    rSum_nonneg l fun x _ => rSum_nonneg l fun y _ => QRat.sq_nonneg _
  have h2 := QRat.le_of_eqv_right hnn hlag
  let U := rSum l (fun x => f x * f x) * rSum l (fun x => g x * g x)
  let V := rSum l (fun x => f x * g x) * rSum l (fun x => f x * g x)
  change (0 : Int) * ((1 * (U.den * V.den) : Nat) : Int) ≤ (2 * (U.num * (V.den : Int) - V.num * (U.den : Int))) * 1 at h2
  change V.num * (U.den : Int) ≤ U.num * (V.den : Int); omega

/-- **Exact 2-CS + Parseval Phase-Graph Extraction (`u3_to_phase_graph`):**
    From `U3Raw P f ≥ P⁴ / K_u3` (with `|f| ≤ 1`, `P ≥ 128`, `E ≥ 2^12 * P^9 * 5^P * K_u3^4`),
    constructs `H ⊆ [0, P)` (`FSet Nat`) and `φ : Nat → Nat` (`φ(H) ⊆ [0, P)`) satisfying:
    1. `∀ h ∈ H, P² ≤ (8 * K_u3) * |dft (Δ_h f) (φ h)|²`,
    2. `P ≤ (8 * K_u3) * H.card` (hence `0 < H.card`),
    3. `H.card ^ 3 ≤ (32768 * K_u3 ^ 4) * modEnergy P H φ`! -/
theorem u3_to_phase_graph {P K_u3 E : Nat} (hP128 : 128 ≤ P) (hK : 1 ≤ K_u3)
    (hE : 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 ≤ E) (R : RatRootOfUnity P E)
    (f : Nat → QRat) (hf : ∀ x, x < P → qAbs (f x) ≤ QRat.one)
    (hU3 : QRat.ofNat (P * P * P * P) ≤ QRat.ofNat K_u3 * U3Raw P f) :
    ∃ (H : FSet Nat) (φ : Nat → Nat),
      0 < H.card ∧
      (∀ h, h ∈ H → h < P) ∧ (∀ h, h ∈ H → φ h < P) ∧
      P ≤ 8 * K_u3 * H.card ∧
      H.card ^ 3 ≤ (524288 * K_u3 ^ 4) * modEnergy P H φ ∧
      ∀ h, h ∈ H → QRat.ofNat (P * P) ≤ QRat.ofNat (8 * K_u3) *
        (dft R.ω P (ofReal (diffFunc P h f)) (φ h)).normSq := by
  have hP3 : 3 ≤ P := by omega
  have hPpos : 0 < P := by omega
  have hE1 : 1 ≤ E := by
    have h1 : 1 ≤ 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hPpos)) (Nat.pow_pos (by decide))) (Nat.pow_pos hK)
    omega
  -- Define `v h r := |dft (Δ_h f) r|²` and `φ h := argmax_{r < P} v h r`.
  let v : Nat → Nat → QRat := fun h r => (dft R.ω P (ofReal (diffFunc P h f)) r).normSq
  let φ : Nat → Nat := fun h => qArgmax (List.range P) (v h)
  have hrange_ne : List.range P ≠ [] := fun h => by
    have := congrArg List.length h; rw [List.length_range] at this; simp at this; omega
  have hφ_lt : ∀ h, φ h < P := fun h => List.mem_range.mp (qArgmax_mem hrange_ne (v h))
  have hφ_max : ∀ h r, r < P → v h r ≤ v h (φ h) :=
    fun h r hr => qArgmax_ge (v h) r (List.mem_range.mpr hr)
  -- Parseval upper bound on `∑_{r < P} v h r ≤ 2 * P²` (actually `≤ (3/2) * P²`, we use `2 * P²`):
  have hv_le_P2 : ∀ h r, v h r ≤ QRat.ofNat (P * P) := by
    intro h r
    have hcs := normSq_gSum_le_rSum (List.range P) (fun x => ofReal (diffFunc P h f) x * χ R.ω P (r * x))
    rw [List.length_range] at hcs
    have ht : ∀ x ∈ List.range P, (ofReal (diffFunc P h f) x * χ R.ω P (r * x)).normSq ≤ QRat.one := by
      intro x hx
      have hm := normSq_mul (ofReal (diffFunc P h f) x) (χ R.ω P (r * x))
      have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P (r * x))) (QRat.mul_one_eqv _))
      have hd := diffFunc_unit (h := h) hPpos hf x (List.mem_range.mp hx)
      have hsq : diffFunc P h f x * diffFunc P h f x ≤ QRat.one :=
        QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv _))
          (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) hd) (by decide : QRat.one * QRat.one ≈q QRat.one))
      have hof : (ofReal (diffFunc P h f) x).normSq ≈q diffFunc P h f x * diffFunc P h f x := by
        unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let c := diffFunc P h f x
        change ((c.num * c.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((c.den * c.den : Nat) : Int)) * ((c.den * c.den : Nat) : Int) =
          (c.num * c.num) * (((c.den * c.den) * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hof) hsq
    have hsum := rSum_le_of_le_const (List.range P) ht
    rw [List.length_range] at hsum
    exact QRat.le_of_eqv_right (QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)) (by
      unfold QRat.eqv QRat.ofNat QRat.one
      change ((P : Int) * ((P : Int) * 1)) * 1 = ((P * P : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind)
  have hpars_v : ∀ h, rSum (List.range P) (v h) ≤ QRat.ofNat (2 * P * P) := by
    intro h
    have hbd : ∀ x, x < P → (ofReal (diffFunc P h f) x).normSq ≤ QRat.one := by
      intro x hx
      have hd := diffFunc_unit (h := h) hPpos hf x hx
      have hsq : diffFunc P h f x * diffFunc P h f x ≤ QRat.one :=
        QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv _))
          (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) hd) (by decide : QRat.one * QRat.one ≈q QRat.one))
      have hof : (ofReal (diffFunc P h f) x).normSq ≈q diffFunc P h f x * diffFunc P h f x := by
        unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let c := diffFunc P h f x
        change ((c.num * c.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((c.den * c.den : Nat) : Int)) * ((c.den * c.den : Nat) : Int) =
          (c.num * c.num) * (((c.den * c.den) * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left hof hsq
    have hp := (dft_parseval_approx hP3 hE1 R (ofReal (diffFunc P h f)) (by decide) hbd).1
    have hsum_f := rSum_le_of_le_const (List.range P) (fun x hx => hbd x (List.mem_range.mp hx))
    rw [List.length_range] at hsum_f
    -- `E * (∑ v - P * ∑ |Δf|²) ≤ 16 P⁵ 5^P ≤ E * P²`!
    have herr_le : 16 * P * P * P * P * P * 5 ^ P ≤ E * (P * P) := by
      have hp9 : P ^ 9 = P * P * P * P * P * (P * P) * (P * P) := by simp [Nat.pow_succ]; grind
      have h1 : 16 * P * P * P * P * P * 5 ^ P ≤ 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 * (P * P) := by
        have ha : 1 ≤ P * P * (P * P) * K_u3 ^ 4 * (P * P) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hPpos hPpos) (Nat.mul_pos hPpos hPpos)) (Nat.pow_pos hK)) (Nat.mul_pos hPpos hPpos)
        have hb := Nat.mul_le_mul (by decide : 16 ≤ 2 ^ 12) (Nat.le_mul_of_pos_right (P * P * P * P * P * 5 ^ P) ha)
        rw [hp9]; grind
      exact Nat.le_trans h1 (Nat.mul_le_mul_right (P * P) hE)
    let L := rSum (List.range P) (v h)
    let M := QRat.ofNat P * rSum (List.range P) (fun x => (ofReal (diffFunc P h f) x).normSq)
    have hM_le : M ≤ QRat.ofNat (P * P) :=
      QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum_f) (by
        unfold QRat.eqv QRat.ofNat QRat.one
        change ((P : Int) * ((P : Int) * 1)) * 1 = ((P * P : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind)
    change ((E : Int) * (L.num * (M.den : Int) - M.num * (L.den : Int))) * ((1 * 1 : Nat) : Int) ≤
      (((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) * 1) * ((1 * (L.den * M.den) : Nat) : Int) at hp
    change M.num * 1 ≤ ((P * P : Nat) : Int) * (M.den : Int) at hM_le
    change L.num * 1 ≤ ((2 * P * P : Nat) : Int) * (L.den : Int)
    have hLd := QRat.den_int_pos L; have hMd := QRat.den_int_pos M
    have hEint : (0 : Int) < (E : Int) := by omega
    have herr_i : ((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) ≤ (E : Int) * ((P * P : Nat) : Int) := by
      have := Int.ofNat_le.mpr herr_le; simp only [Int.natCast_mul] at this ⊢; exact this
    simp only [Int.natCast_mul, Int.natCast_one] at hp hM_le herr_i ⊢
    have h1 := Int.mul_le_mul_of_nonneg_right herr_i (Int.mul_nonneg (Int.le_of_lt hLd) (Int.le_of_lt hMd))
    have h2 : (E : Int) * (L.num * (M.den : Int) - M.num * (L.den : Int)) ≤ (E : Int) * (((P : Int) * (P : Int)) * ((L.den : Int) * (M.den : Int))) := by grind
    have h3 := Int.le_of_mul_le_mul_left h2 hEint
    have h4 := Int.mul_le_mul_of_nonneg_right hM_le (Int.le_of_lt hLd)
    have h5 : L.num * (M.den : Int) ≤ (2 * (P : Int) * (P : Int) * (L.den : Int)) * (M.den : Int) := by grind
    have h6 := Int.le_of_mul_le_mul_right h5 hMd
    grind
  -- 1. Derive `∑_{h < P} v h (φ h) ≥ P³ / (4 * K_u3)`!
  have hsum_v_lb : QRat.ofNat (P * P * P) ≤ QRat.ofNat (4 * K_u3) * rSum (List.range P) (fun h => v h (φ h)) := by
    have hstep_h : ∀ h ∈ List.range P,
        QRat.ofNat E * (QRat.ofNat P * U2Raw P (diffFunc P h f) - QRat.ofNat (2 * P * P) * v h (φ h)) ≤
        QRat.ofNat (32 * P ^ 7 * 5 ^ P) := by
      intro h _
      have hu2 := u2_le_dft4_approx hP3 hE1 R (diffFunc P h f) (diffFunc_unit hPpos hf)
      have hv4 : rSum (List.range P) (fun r => v h r * v h r) ≤ QRat.ofNat (2 * P * P) * v h (φ h) := by
        have ht : ∀ r ∈ List.range P, v h r * v h r ≤ v h (φ h) * v h r := fun r hr =>
          QRat.mul_le_mul_of_nonneg_right (hφ_max h r (List.mem_range.mp hr)) (GaussRat.normSq_nonneg _)
        have hs := QRat.le_of_eqv_right (rSum_le_rSum (List.range P) ht) (rSum_mul_left (List.range P) (v h (φ h)) (v h))
        have hm := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (dft R.ω P (ofReal (diffFunc P h f)) (φ h))) (hpars_v h)
        exact QRat.le_trans hs (QRat.le_of_eqv_right hm (QRat.mul_comm_eqv _ _))
      have hsub : QRat.ofNat P * U2Raw P (diffFunc P h f) - QRat.ofNat (2 * P * P) * v h (φ h) ≤
          QRat.ofNat P * U2Raw P (diffFunc P h f) - rSum (List.range P) (fun r => v h r * v h r) := by
        let A := QRat.ofNat P * U2Raw P (diffFunc P h f)
        let B := rSum (List.range P) (fun r => v h r * v h r)
        let C := QRat.ofNat (2 * P * P) * v h (φ h)
        change B.num * (C.den : Int) ≤ C.num * (B.den : Int) at hv4
        change (A.num * (C.den : Int) - C.num * (A.den : Int)) * ((A.den * B.den : Nat) : Int) ≤
          (A.num * (B.den : Int) - B.num * (A.den : Int)) * ((A.den * C.den : Nat) : Int)
        have hAd := QRat.den_int_pos A
        have hm := Int.mul_le_mul_of_nonneg_left hv4 (Int.mul_nonneg (Int.le_of_lt hAd) (Int.le_of_lt hAd))
        simp only [Int.natCast_mul]; grind
      exact QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg E) hsub) hu2
    have hsum_h := rSum_le_of_le_const (List.range P) hstep_h
    rw [List.length_range] at hsum_h
    have hpull : rSum (List.range P) (fun h => QRat.ofNat E * (QRat.ofNat P * U2Raw P (diffFunc P h f) - QRat.ofNat (2 * P * P) * v h (φ h))) ≈q
        QRat.ofNat E * (QRat.ofNat P * U3Raw P f - QRat.ofNat (2 * P * P) * rSum (List.range P) (fun h => v h (φ h))) :=
      QRat.eqv_trans (rSum_mul_left (List.range P) (QRat.ofNat E) _)
        (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_trans (rSum_sub (List.range P) _ _)
          (QRat.eqv_sub_congr (rSum_mul_left (List.range P) (QRat.ofNat P) _)
            (rSum_mul_left (List.range P) (QRat.ofNat (2 * P * P)) _))))
    have hcomb := QRat.le_of_eqv_left (QRat.eqv_symm hpull) hsum_h
    -- Note `P * (32 P^7 5^P) * 2 * K_u3 ≤ E * P^5`!
    have herr_le : 64 * K_u3 * P ^ 8 * 5 ^ P ≤ E * P ^ 5 := by
      have hK4 : K_u3 ≤ K_u3 ^ 4 := by
        calc K_u3 = K_u3 ^ 1 := (Nat.pow_one K_u3).symm
          _ ≤ K_u3 ^ 4 := Nat.pow_le_pow_right hK (by decide)
      have hP89 : P ^ 8 ≤ P ^ 9 := Nat.pow_le_pow_right hPpos (by decide)
      have ha : 64 * K_u3 * P ^ 8 * 5 ^ P ≤ 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 := by
        have hm := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 64 ≤ 2 ^ 12) hP89) hK4
        have hm2 := Nat.mul_le_mul_right (5 ^ P) hm; grind
      have h5 : 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 ≤ E * P ^ 5 :=
        Nat.le_trans hE (Nat.le_mul_of_pos_right E (Nat.pow_pos hPpos))
      exact Nat.le_trans ha h5
    let U := U3Raw P f
    let S := rSum (List.range P) (fun h => v h (φ h))
    change ((P * P * P * P : Nat) : Int) * ((1 * U.den : Nat) : Int) ≤ ((K_u3 : Int) * U.num) * 1 at hU3
    change ((E : Int) * (((P : Int) * U.num) * ((1 * S.den : Nat) : Int) - (((2 * P * P : Nat) : Int) * S.num) * ((1 * U.den : Nat) : Int))) * ((1 * 1 : Nat) : Int) ≤
      ((P : Int) * ((32 * P ^ 7 * 5 ^ P : Nat) : Int)) * ((1 * ((1 * U.den) * (1 * S.den)) : Nat) : Int) at hcomb
    change ((P * P * P : Nat) : Int) * ((1 * S.den : Nat) : Int) ≤ (((4 * K_u3 : Nat) : Int) * S.num) * 1
    have hUd := QRat.den_int_pos U; have hSd := QRat.den_int_pos S
    have hEint : (0 : Int) < (E : Int) := by omega
    have hP2_pos : (0 : Int) < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
    have herr_i : (2 * (K_u3 : Int)) * ((P : Int) * ((32 * P ^ 7 * 5 ^ P : Nat) : Int)) ≤ (E : Int) * ((P ^ 5 : Nat) : Int) := by
      have hp8 : P * (32 * P ^ 7 * 5 ^ P) = 32 * P ^ 8 * 5 ^ P := by
        have h : P * P ^ 7 = P ^ 8 := by rw [Nat.mul_comm, ← Nat.pow_succ]
        grind
      have h := Int.ofNat_le.mpr herr_le
      have hrew : ((2 * K_u3 * (P * (32 * P ^ 7 * 5 ^ P)) : Nat) : Int) = ((64 * K_u3 * P ^ 8 * 5 ^ P : Nat) : Int) := by
        rw [hp8]; congr 1; grind
      simp only [Int.natCast_mul] at h hrew ⊢; grind
    have hp5 : ((P ^ 5 : Nat) : Int) = (P : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) := by
      have : P ^ 5 = P * P * P * P * P := by simp [Nat.pow_succ]
      rw [this]; simp only [Int.natCast_mul]
    simp only [Int.natCast_mul, Int.natCast_one] at hU3 hcomb ⊢
    have hm1 := Int.mul_le_mul_of_nonneg_left hcomb (by omega : (0 : Int) ≤ 2 * (K_u3 : Int))
    have hm2 := Int.mul_le_mul_of_nonneg_right herr_i (Int.mul_nonneg (Int.le_of_lt hUd) (Int.le_of_lt hSd))
    have hm3 := Int.mul_le_mul_of_nonneg_left hU3 (Int.mul_nonneg (Int.le_of_lt hEint) (Int.mul_nonneg (by omega : (0 : Int) ≤ 2 * (P : Int)) (Int.le_of_lt hSd)))
    have hstep : (E : Int) * (((P : Int) * (P : Int)) * ((P : Int) * (P : Int) * (P : Int) * (S.den : Int))) ≤
        (E : Int) * (((P : Int) * (P : Int)) * (4 * (K_u3 : Int) * S.num)) := by
      -- Multiply by `U.den > 0` first!
      have hU : (E : Int) * (((P : Int) * (P : Int)) * ((P : Int) * (P : Int) * (P : Int) * (S.den : Int))) * (U.den : Int) ≤
          (E : Int) * (((P : Int) * (P : Int)) * (4 * (K_u3 : Int) * S.num)) * (U.den : Int) := by grind
      exact Int.le_of_mul_le_mul_right hU hUd
    have hstep2 := Int.le_of_mul_le_mul_left hstep hEint
    have hstep3 := Int.le_of_mul_le_mul_left hstep2 hP2_pos
    grind
  -- 2. Define the heavy set `H := {h < P : P² ≤ (8 * K_u3) * v h (φ h)}`!
  let isHeavy : Nat → Bool := fun h => decide (QRat.ofNat (P * P) ≤ QRat.ofNat (8 * K_u3) * v h (φ h))
  let Hlist : List Nat := (List.range P).filter isHeavy
  let H : FSet Nat := ⟨Hlist, List.Pairwise.filter _ List.nodup_range⟩
  have hH_mem : ∀ h, h ∈ H ↔ h < P ∧ QRat.ofNat (P * P) ≤ QRat.ofNat (8 * K_u3) * v h (φ h) := by
    intro h; change h ∈ Hlist ↔ _; unfold Hlist isHeavy
    simp [List.mem_filter, List.mem_range]
  have hH_lt : ∀ h, h ∈ H → h < P := fun h hh => (hH_mem h).mp hh |>.1
  have hH_heavy : ∀ h, h ∈ H → QRat.ofNat (P * P) ≤ QRat.ofNat (8 * K_u3) * v h (φ h) :=
    fun h hh => (hH_mem h).mp hh |>.2
  -- Show `∑_{h ∈ Hlist} v h (φ h) ≥ P³ / (8 * K_u3)` and `P ≤ 8 * K_u3 * H.card`!
  have hsplit_sum : rSum (List.range P) (fun h => v h (φ h)) ≈q
      rSum Hlist (fun h => v h (φ h)) + rSum ((List.range P).filter (fun h => !isHeavy h)) (fun h => v h (φ h)) := by
    have hgen : ∀ (l : List Nat) (p : Nat → Bool) (g : Nat → QRat),
        rSum l g ≈q rSum (l.filter p) g + rSum (l.filter (fun x => !p x)) g := by
      intro l p g; induction l with
      | nil => simp [rSum]; decide
      | cons a as ih =>
        simp only [rSum, List.filter_cons]
        cases hpa : p a
        · simp only [Bool.not_false]
          have h1 := QRat.eqv_add_congr (QRat.eqv_refl (g a)) ih
          have h2 : g a + (rSum (as.filter p) g + rSum (as.filter (fun x => !p x)) g) ≈q
              rSum (as.filter p) g + (g a + rSum (as.filter (fun x => !p x)) g) := by
            exact QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _))
              (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv _ _) (QRat.eqv_refl _))
                (QRat.add_assoc_eqv _ _ _))
          exact QRat.eqv_trans h1 h2
        · simp only [Bool.not_true]
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl (g a)) ih) (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _))
    exact hgen (List.range P) isHeavy (fun h => v h (φ h))
  have hlight_ub : QRat.ofNat (8 * K_u3) * rSum ((List.range P).filter (fun h => !isHeavy h)) (fun h => v h (φ h)) ≤
      QRat.ofNat (P * P * P) := by
    have ht : ∀ h ∈ (List.range P).filter (fun h => !isHeavy h),
        QRat.ofNat (8 * K_u3) * v h (φ h) ≤ QRat.ofNat (P * P) := by
      intro h hh
      have hnb : !isHeavy h = true := (List.mem_filter.mp hh).2
      have hnot : ¬ (QRat.ofNat (P * P) ≤ QRat.ofNat (8 * K_u3) * v h (φ h)) := by
        intro hle; have : isHeavy h = true := decide_eq_true hle; rw [this] at hnb; simp at hnb
      have hlt := qrat_lt_of_not_le hnot
      let A := QRat.ofNat (8 * K_u3) * v h (φ h); let B := QRat.ofNat (P * P)
      change A.num * (B.den : Int) < B.num * (A.den : Int) at hlt
      change A.num * (B.den : Int) ≤ B.num * (A.den : Int); omega
    have hsum := rSum_le_of_le_const _ ht
    have hlen : ((List.range P).filter (fun h => !isHeavy h)).length ≤ P := by
      calc ((List.range P).filter _).length ≤ (List.range P).length := List.length_filter_le _ _
        _ = P := List.length_range
    have h1 := QRat.le_of_eqv_left (QRat.eqv_symm (rSum_mul_left _ (QRat.ofNat (8 * K_u3)) _)) hsum
    have h2 : QRat.ofNat (((List.range P).filter (fun h => !isHeavy h)).length) * QRat.ofNat (P * P) ≤ QRat.ofNat (P * P * P) := by
      unfold QRat.ofNat
      change ((((List.range P).filter (fun h => !isHeavy h)).length : Int) * ((P * P : Nat) : Int)) * 1 ≤
        ((P * P * P : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have hmul := Nat.mul_le_mul_right (P * P) hlen
      have hmul_i := Int.ofNat_le.mpr hmul; simp only [Int.natCast_mul] at hmul_i; grind
    exact QRat.le_trans h1 h2
  have hSH_lb : QRat.ofNat (P * P * P) ≤ QRat.ofNat (8 * K_u3) * rSum Hlist (fun h => v h (φ h)) := by
    let SH := rSum Hlist (fun h => v h (φ h))
    let SL := rSum ((List.range P).filter (fun h => !isHeavy h)) (fun h => v h (φ h))
    have htot := QRat.le_of_eqv_right hsum_v_lb (QRat.eqv_mul_congr (QRat.eqv_refl _) hsplit_sum)
    change ((P * P * P : Nat) : Int) * ((1 * (SH.den * SL.den) : Nat) : Int) ≤
      (((4 * K_u3 : Nat) : Int) * (SH.num * (SL.den : Int) + SL.num * (SH.den : Int))) * 1 at htot
    change (((8 * K_u3 : Nat) : Int) * SL.num) * 1 ≤ ((P * P * P : Nat) : Int) * ((1 * SL.den : Nat) : Int) at hlight_ub
    change ((P * P * P : Nat) : Int) * ((1 * SH.den : Nat) : Int) ≤ (((8 * K_u3 : Nat) : Int) * SH.num) * 1
    have hSHd := QRat.den_int_pos SH; have hSLd := QRat.den_int_pos SL
    simp only [Int.natCast_mul, Int.natCast_one] at htot hlight_ub ⊢
    have hm := Int.mul_le_mul_of_nonneg_right hlight_ub (Int.le_of_lt hSHd)
    have hstep : (((P : Int) * (P : Int) * (P : Int)) * (SH.den : Int)) * (SL.den : Int) ≤
        ((8 * (K_u3 : Int)) * SH.num) * (SL.den : Int) := by grind
    have hres := Int.le_of_mul_le_mul_right hstep hSLd; grind
  have hH_card_lb : P ≤ 8 * K_u3 * H.card := by
    have hSH_ub : rSum Hlist (fun h => v h (φ h)) ≤ QRat.ofNat (H.card * (P * P)) := by
      have hs := rSum_le_of_le_const Hlist (fun h _ => hv_le_P2 h (φ h))
      exact QRat.le_of_eqv_right hs (by
        unfold QRat.eqv QRat.ofNat; change ((Hlist.length : Int) * ((P * P : Nat) : Int)) * 1 =
          ((Hlist.length * (P * P) : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind)
    have h1 := QRat.le_trans hSH_lb (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (8 * K_u3)) hSH_ub)
    change ((P * P * P : Nat) : Int) * ((1 * 1 : Nat) : Int) ≤
      (((8 * K_u3 : Nat) : Int) * ((H.card * (P * P) : Nat) : Int)) * 1 at h1
    simp only [Int.natCast_mul, Int.natCast_one] at h1
    have hP2_pos : (0 : Int) < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
    have h2 : (P : Int) * ((P : Int) * (P : Int)) ≤ (8 * (K_u3 : Int) * (H.card : Int)) * ((P : Int) * (P : Int)) := by grind
    have h3 := Int.le_of_mul_le_mul_right h2 hP2_pos
    have h4 : (P : Int) ≤ ((8 * K_u3 * H.card : Nat) : Int) := by simp only [Int.natCast_mul]; grind
    exact Int.ofNat_le.mp h4
  have hH_pos : 0 < H.card := by
    by_cases h0 : H.card = 0
    · rw [h0, Nat.mul_zero] at hH_card_lb; omega
    · omega
  -- 3. 2-CS + Parseval: prove `H.card ^ 3 ≤ (32768 * K_u3 ^ 4) * modEnergy P H φ`!
  -- Step 3A: Compare `S := ∑_{h ∈ Hlist} v h (φ h)` with
  -- `S_ap := ∑_{x < P} ∑_{u < P} f(x) f(subMod P x u) * Re(∑_{h ∈ Hlist} f(x+h) f(subMod P x u + h) χ(φ h * u))`.
  let S := rSum Hlist (fun h => v h (φ h))
  let W_xu : Nat → Nat → GaussRat := fun x u =>
    gSum Hlist (fun h => ofReal (fun _ => f ((x + h) % P) * f ((subMod P x u + h) % P)) 0 * χ R.ω P (φ h * u))
  let S_ap : QRat := rSum (List.range P) (fun x => rSum (List.range P) (fun u =>
    (f x * f (subMod P x u)) * (W_xu x u).re))
  have hS_close : QRat.ofNat E * (S - S_ap) ≤ QRat.ofNat (2 * P ^ 3) := by
    -- Expand `v h (φ h) = ∑_{x, y < P} f(x) f(x+h) f(y) f(y+h) Re(χ(φ h * x) conj(χ(φ h * y)))`
    -- and reindex `y = subMod P x u`!
    have hv_exp : ∀ h, v h (φ h) ≈q rSum (List.range P) (fun x => rSum (List.range P) (fun u =>
        (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) *
          (χ R.ω P (φ h * x) * (χ R.ω P (φ h * subMod P x u)).conj).re)) := by
      intro h
      have e1 := normSq_gSum_expand (List.range P) (fun x => ofReal (diffFunc P h f) x * χ R.ω P (φ h * x))
      have e2 := rSum_eqv_congr (List.range P) fun x _ => QRat.eqv_symm (rSum_sub_range hPpos x
        (fun y => (ofReal (diffFunc P h f) x * χ R.ω P (φ h * x) * (ofReal (diffFunc P h f) y * χ R.ω P (φ h * y)).conj).re))
      have e3 := rSum_eqv_congr (List.range P) fun x _ => rSum_eqv_congr (List.range P) fun u _ => by
        let a := diffFunc P h f x; let b := diffFunc P h f (subMod P x u)
        let c1 := χ R.ω P (φ h * x); let c2 := (χ R.ω P (φ h * subMod P x u)).conj
        have hre : (ofReal (diffFunc P h f) x * c1 * (ofReal (diffFunc P h f) (subMod P x u) * χ R.ω P (φ h * subMod P x u)).conj).re ≈q
            (a * b) * (c1 * c2).re :=
          ofReal_mul_conj_re a b c1 (χ R.ω P (φ h * subMod P x u))
        have hreg : a * b ≈q (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) := by
          unfold a b diffFunc QRat.eqv
          let p1 := f x; let p2 := f ((x + h) % P); let q1 := f (subMod P x u); let q2 := f ((subMod P x u + h) % P)
          change ((p1.num * p2.num) * (q1.num * q2.num)) * (((p1.den * q1.den) * (p2.den * q2.den) : Nat) : Int) =
            ((p1.num * q1.num) * (p2.num * q2.num)) * (((p1.den * p2.den) * (q1.den * q2.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_trans hre (QRat.eqv_mul_congr hreg (QRat.eqv_refl _))
      exact QRat.eqv_trans e1 (QRat.eqv_trans e2 e3)
    have hSap_exp : S_ap ≈q rSum Hlist (fun h => rSum (List.range P) (fun x => rSum (List.range P) (fun u =>
        (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) * (χ R.ω P (φ h * u)).re))) := by
      have s1 : S_ap ≈q rSum (List.range P) (fun x => rSum (List.range P) (fun u =>
          rSum Hlist (fun h => (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) * (χ R.ω P (φ h * u)).re))) := by
        apply rSum_eqv_congr (List.range P); intro x _
        apply rSum_eqv_congr (List.range P); intro u _
        have hre := gSum_re_eqv Hlist (fun h => ofReal (fun _ => f ((x + h) % P) * f ((subMod P x u + h) % P)) 0 * χ R.ω P (φ h * u))
        have hmul := QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hre)
          (QRat.eqv_symm (rSum_mul_left Hlist (f x * f (subMod P x u)) _))
        refine QRat.eqv_trans hmul (rSum_eqv_congr Hlist fun h _ => ?_)
        have hterm : (ofReal (fun _ => f ((x + h) % P) * f ((subMod P x u + h) % P)) 0 * χ R.ω P (φ h * u)).re ≈q
            (f ((x + h) % P) * f ((subMod P x u + h) % P)) * (χ R.ω P (φ h * u)).re := by
          unfold ofReal QRat.zero QRat.eqv; let a := f ((x + h) % P) * f ((subMod P x u + h) % P); let z := χ R.ω P (φ h * u)
          change ((a.num * z.re.num) * ((1 * z.im.den : Nat) : Int) - (0 * z.im.num) * ((a.den * z.re.den : Nat) : Int)) * ((a.den * z.re.den : Nat) : Int) =
            (a.num * z.re.num) * (((a.den * z.re.den) * (1 * z.im.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hterm) (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _))
      have s2 := rSum_eqv_congr (List.range P) fun x _ => rSum_swap (List.range P) Hlist
        (fun u h => (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) * (χ R.ω P (φ h * u)).re)
      have s3 := rSum_swap (List.range P) Hlist (fun x h => rSum (List.range P) (fun u =>
        (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) * (χ R.ω P (φ h * u)).re))
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
    -- Pointwise error: for every `h ∈ Hlist, x < P, u < P`:
    -- `E * (term_v - term_ap) ≤ 2`!
    have hpt_err : ∀ h ∈ Hlist, ∀ x ∈ List.range P, ∀ u ∈ List.range P,
        QRat.ofNat E * ((f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) *
            (χ R.ω P (φ h * x) * (χ R.ω P (φ h * subMod P x u)).conj).re -
          (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) * (χ R.ω P (φ h * u)).re) ≤
        QRat.ofNat 2 := by
      intro h _ x hx u hu
      have hxlt := List.mem_range.mp hx; have hult := List.mem_range.mp hu
      have hsub_eq : subMod P (φ h * x) (φ h * subMod P x u) = (φ h * u) % P := by
        rw [← mul_subMod_mod hPpos (φ h) x (subMod P x u)]
        have hcan : subMod P x (subMod P x u) = u := by
          have h1 : addMod P (subMod P x (subMod P x u)) (subMod P x u) = x :=
            addMod_subMod_cancel hPpos hxlt (subMod P x u)
          have h2 : addMod P u (subMod P x u) = x := by
            rw [addMod_comm]; exact addMod_subMod_cancel hPpos hxlt u
          exact addMod_cancel_right hPpos (subMod_lt hPpos _ _) hult (subMod P x u) (h1.trans h2.symm)
        rw [hcan]
      have hχ_eq : χ R.ω P (subMod P (φ h * x) (φ h * subMod P x u)) = χ R.ω P (φ h * u) := by
        unfold χ; rw [hsub_eq, Nat.mod_mod]
      let dz := χ R.ω P (φ h * x) * (χ R.ω P (φ h * subMod P x u)).conj - χ R.ω P (φ h * u)
      have hdz_bd : QRat.ofNat (E * E) * dz.normSq ≤ QRat.ofNat 4 := by
        have h1 := χ_mul_conj_sub_χ_subMod_normSq hP3 R (φ h * x) (φ h * subMod P x u)
        rw [hχ_eq] at h1
        have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) h1
        have hre : QRat.ofNat (E * E) * (QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq) ≈q
            QRat.ofNat 4 * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
          unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
          change (((E * E : Nat) : Int) * (4 * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
            (4 * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_trans (QRat.le_of_eqv_right h2 hre)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 4) R.pow_P_close) (QRat.mul_one_eqv _))
      have hre_le : QRat.ofNat E * qAbs dz.re ≤ QRat.ofNat 2 := by
        have hsq1 : dz.re * dz.re ≤ dz.normSq := by
          unfold GaussRat.normSq
          exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
        have hsq2 := QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hsq1) hdz_bd
        have hsq3 : (QRat.ofNat E * qAbs dz.re) * (QRat.ofNat E * qAbs dz.re) ≤ QRat.ofNat 2 * QRat.ofNat 2 := by
          have hrew : (QRat.ofNat E * qAbs dz.re) * (QRat.ofNat E * qAbs dz.re) ≈q QRat.ofNat (E * E) * (dz.re * dz.re) := by
            have h1 : (QRat.ofNat E * qAbs dz.re) * (QRat.ofNat E * qAbs dz.re) ≈q QRat.ofNat (E * E) * (qAbs dz.re * qAbs dz.re) := by
              unfold QRat.eqv QRat.ofNat; let a := qAbs dz.re
              change (((E : Int) * a.num) * ((E : Int) * a.num)) * ((1 * (a.den * a.den) : Nat) : Int) =
                (((E * E : Nat) : Int) * (a.num * a.num)) * (((1 * a.den) * (1 * a.den) : Nat) : Int)
              simp only [Int.natCast_mul, Int.natCast_one]; grind
            exact QRat.eqv_trans h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) (qAbs_sq_eqv dz.re))
          exact QRat.le_of_eqv_left hrew (QRat.le_of_eqv_right hsq2 (by decide))
        have hnn : QRat.zero ≤ QRat.ofNat E * qAbs dz.re := by
          have hq := qAbs_nonneg dz.re; let x := qAbs dz.re
          change (0 : Int) * (x.den : Int) ≤ x.num * 1 at hq
          change (0 : Int) * ((1 * x.den : Nat) : Int) ≤ ((E : Int) * x.num) * 1
          have := Int.mul_nonneg (Int.natCast_nonneg E) (by omega : 0 ≤ x.num); omega
        exact qrat_le_of_sq_le hnn (by decide) hsq3
      let coef := (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P))
      have hcoef_bd : qAbs coef ≤ QRat.one :=
        qAbs_mul_le_one (qAbs_mul_le_one (hf x hxlt) (hf _ (subMod_lt hPpos _ _)))
          (qAbs_mul_le_one (hf _ (Nat.mod_lt _ hPpos)) (hf _ (Nat.mod_lt _ hPpos)))
      have hfac : coef * (χ R.ω P (φ h * x) * (χ R.ω P (φ h * subMod P x u)).conj).re - coef * (χ R.ω P (φ h * u)).re ≈q
          coef * dz.re := QRat.eqv_symm (QRat.mul_sub_eqv coef _ _)
      have hbd1 : coef * dz.re ≤ qAbs dz.re := by
        have h1 := le_qAbs (coef * dz.re)
        have h2 := QRat.le_of_eqv_right h1 (qAbs_mul_eqv coef dz.re)
        have h3 := QRat.mul_le_mul_of_nonneg_right hcoef_bd (qAbs_nonneg dz.re)
        exact QRat.le_trans h2 (QRat.le_of_eqv_right h3 (QRat.one_mul_eqv _))
      exact QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) hfac)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg E) hbd1)) hre_le
    have hsum := rSum_le_of_le_const Hlist (fun h hh => rSum_le_of_le_const (List.range P) (fun x hx =>
      rSum_le_of_le_const (List.range P) (fun u hu => hpt_err h hh x hx u hu)))
    simp only [List.length_range] at hsum
    have hpull : rSum Hlist (fun h => rSum (List.range P) (fun x => rSum (List.range P) (fun u =>
        QRat.ofNat E * ((f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) *
          (χ R.ω P (φ h * x) * (χ R.ω P (φ h * subMod P x u)).conj).re -
        (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) * (χ R.ω P (φ h * u)).re)))) ≈q
        QRat.ofNat E * (S - S_ap) := by
      let A_t : Nat → Nat → Nat → QRat := fun h x u =>
        (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) *
          (χ R.ω P (φ h * x) * (χ R.ω P (φ h * subMod P x u)).conj).re
      let B_t : Nat → Nat → Nat → QRat := fun h x u =>
        (f x * f (subMod P x u)) * (f ((x + h) % P) * f ((subMod P x u + h) % P)) * (χ R.ω P (φ h * u)).re
      have s1 := rSum_eqv_congr Hlist fun h _ => rSum_eqv_congr (List.range P) fun x _ =>
        QRat.eqv_trans (rSum_mul_left (List.range P) (QRat.ofNat E) (fun u => A_t h x u - B_t h x u))
          (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) (rSum_sub (List.range P) (A_t h x) (B_t h x)))
      have s2 := rSum_eqv_congr Hlist fun h _ =>
        QRat.eqv_trans (rSum_mul_left (List.range P) (QRat.ofNat E) (fun x => rSum (List.range P) (A_t h x) - rSum (List.range P) (B_t h x)))
          (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) (rSum_sub (List.range P) (fun x => rSum (List.range P) (A_t h x)) (fun x => rSum (List.range P) (B_t h x))))
      have s3 := QRat.eqv_trans (rSum_mul_left Hlist (QRat.ofNat E) (fun h => rSum (List.range P) (fun x => rSum (List.range P) (A_t h x)) - rSum (List.range P) (fun x => rSum (List.range P) (B_t h x))))
        (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) (rSum_sub Hlist (fun h => rSum (List.range P) (fun x => rSum (List.range P) (A_t h x))) (fun h => rSum (List.range P) (fun x => rSum (List.range P) (B_t h x)))))
      have s4 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E))
        (QRat.eqv_sub_congr (QRat.eqv_symm (rSum_eqv_congr Hlist fun h _ => hv_exp h)) (QRat.eqv_symm hSap_exp))
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans s3 s4))
    have hHleP : Hlist.length ≤ P := by
      calc Hlist.length ≤ (List.range P).length := List.length_filter_le _ _
        _ = P := List.length_range
    have hrhs_le : QRat.ofNat Hlist.length * (QRat.ofNat P * (QRat.ofNat P * QRat.ofNat 2)) ≤ QRat.ofNat (2 * P ^ 3) := by
      unfold QRat.ofNat
      change ((Hlist.length : Int) * ((P : Int) * ((P : Int) * 2))) * 1 ≤ ((2 * P ^ 3 : Nat) : Int) * ((1 * (1 * (1 * 1)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have hp3 : 2 * P ^ 3 = P * (P * (P * 2)) := by simp [Nat.pow_succ]; grind
      have hm := Nat.mul_le_mul_right (P * (P * 2)) hHleP
      have hmi := Int.ofNat_le.mpr hm; rw [← hp3] at hmi; simp only [Int.natCast_mul] at hmi; grind
    exact QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_symm hpull) hsum) hrhs_le
  -- From `S ≥ P³ / (8 K_u3)` and `E * (S - S_ap) ≤ 2 P³`, deduce `S_ap ≥ P³ / (16 K_u3)`!
  have hSap_lb : QRat.ofNat (P * P * P) ≤ QRat.ofNat (16 * K_u3) * S_ap := by
    have herr_le : 32 * K_u3 ≤ E := by
      have h1 : 32 * K_u3 ≤ 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 := by
        have hK4 : K_u3 ≤ K_u3 ^ 4 := by
          calc K_u3 = K_u3 ^ 1 := (Nat.pow_one K_u3).symm
            _ ≤ K_u3 ^ 4 := Nat.pow_le_pow_right hK (by decide)
        have hpos : 1 ≤ P ^ 9 * 5 ^ P := Nat.mul_pos (Nat.pow_pos hPpos) (Nat.pow_pos (by decide))
        have hm := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 32 ≤ 2 ^ 12) hpos) hK4; grind
      omega
    change ((P * P * P : Nat) : Int) * ((1 * S.den : Nat) : Int) ≤ (((8 * K_u3 : Nat) : Int) * S.num) * 1 at hSH_lb
    change ((E : Int) * (S.num * (S_ap.den : Int) - S_ap.num * (S.den : Int))) * 1 ≤
      ((2 * P ^ 3 : Nat) : Int) * ((1 * (S.den * S_ap.den) : Nat) : Int) at hS_close
    change ((P * P * P : Nat) : Int) * ((1 * S_ap.den : Nat) : Int) ≤ (((16 * K_u3 : Nat) : Int) * S_ap.num) * 1
    have hSd := QRat.den_int_pos S; have hAd := QRat.den_int_pos S_ap
    have hEint : (0 : Int) < (E : Int) := by omega
    have hp3 : 2 * P ^ 3 = 2 * (P * P * P) := by simp [Nat.pow_succ]
    rw [hp3] at hS_close
    simp only [Int.natCast_mul, Int.natCast_one] at hSH_lb hS_close ⊢
    have h1 := Int.mul_le_mul_of_nonneg_left hS_close (by omega : (0 : Int) ≤ 16 * (K_u3 : Int))
    have h2 := Int.mul_le_mul_of_nonneg_left hSH_lb (Int.mul_nonneg (Int.le_of_lt hEint) (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (Int.le_of_lt hAd)))
    have h3 : (16 * (K_u3 : Int)) * (2 * ((P : Int) * (P : Int) * (P : Int))) ≤ (E : Int) * ((P : Int) * (P : Int) * (P : Int)) := by
      have ha : (32 * (K_u3 : Int)) ≤ (E : Int) := by have := Int.ofNat_le.mpr herr_le; simp only [Int.natCast_mul] at this; exact this
      have hPnn : (0 : Int) ≤ (P : Int) := Int.natCast_nonneg P
      have hb := Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg (Int.mul_nonneg hPnn hPnn) hPnn)
      grind
    have h4 := Int.mul_le_mul_of_nonneg_right h3 (Int.mul_nonneg (Int.le_of_lt hSd) (Int.le_of_lt hAd))
    have h5 : (E : Int) * (((P : Int) * (P : Int) * (P : Int)) * (S_ap.den : Int)) * (S.den : Int) ≤
        (E : Int) * ((16 * (K_u3 : Int)) * S_ap.num) * (S.den : Int) := by grind
    have h6 := Int.le_of_mul_le_mul_right h5 hSd
    have h7 := Int.le_of_mul_le_mul_left h6 hEint
    grind
  -- Step 3B: Cauchy–Schwarz #1 on `(x, u)` gives `S_ap² ≤ P² * ∑_{x, u} |W_xu x u|²`!
  have hCS1 : S_ap * S_ap ≤ QRat.ofNat (P * P) * rSum (List.range P) (fun x => rSum (List.range P) (fun u => (W_xu x u).normSq)) := by
    have h1 := rSum2_mul_sq_le_of_unit P (fun x u => f x * f (subMod P x u)) (fun x u => (W_xu x u).re)
      (fun x hx u _ => qAbs_mul_le_one (hf x hx) (hf _ (subMod_lt hPpos _ _)))
    have hre_le : ∀ x ∈ List.range P, ∀ u ∈ List.range P, (W_xu x u).re * (W_xu x u).re ≤ (W_xu x u).normSq := by
      intro x _ u _; unfold GaussRat.normSq
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
    exact QRat.le_trans h1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P))
      (rSum_le_rSum (List.range P) fun x hx => rSum_le_rSum (List.range P) fun u hu => hre_le x hx u hu))
  -- Step 3C: Expand `∑_{x, u} |W_xu x u|²` ≈ `∑_{h₁, h₂ ∈ Hlist} v (subMod P h₂ h₁) (subMod P (φ h₁) (φ h₂))`!
  let M_pair : QRat := rSum Hlist (fun h₁ => rSum Hlist (fun h₂ => v (subMod P h₂ h₁) (subMod P (φ h₁) (φ h₂))))
  have hW_close : QRat.ofNat E * (rSum (List.range P) (fun x => rSum (List.range P) (fun u => (W_xu x u).normSq)) - M_pair) ≤
      QRat.ofNat (4 * P ^ 4) := by
    -- Expand `|W_xu x u|² = ∑_{h₁, h₂ ∈ Hlist} f(x+h₁) f(x-u+h₁) f(x+h₂) f(x-u+h₂) Re(χ(φ h₁ * u) conj(χ(φ h₂ * u)))`,
    -- swap `(x, u)` inside `(h₁, h₂)`, then reindex `a = (x + h₁) % P`, `b = (subMod P x u + h₁) % P`!
    have hW_exp : rSum (List.range P) (fun x => rSum (List.range P) (fun u => (W_xu x u).normSq)) ≈q
        rSum Hlist (fun h₁ => rSum Hlist (fun h₂ =>
          rSum (List.range P) (fun a => rSum (List.range P) (fun b =>
            (diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b) *
            (χ R.ω P (φ h₁ * subMod P a b) * (χ R.ω P (φ h₂ * subMod P a b)).conj).re)))) := by
      have s1 := rSum_eqv_congr (List.range P) fun x _ => rSum_eqv_congr (List.range P) fun u _ =>
        normSq_gSum_expand Hlist (fun h => ofReal (fun _ => f ((x + h) % P) * f ((subMod P x u + h) % P)) 0 * χ R.ω P (φ h * u))
      have s2 := rSum_eqv_congr (List.range P) fun x _ => rSum_eqv_congr (List.range P) fun u _ =>
        rSum_eqv_congr Hlist fun h₁ _ => rSum_eqv_congr Hlist fun h₂ _ => by
          let a := f ((x + h₁) % P) * f ((subMod P x u + h₁) % P)
          let b := f ((x + h₂) % P) * f ((subMod P x u + h₂) % P)
          let c1 := χ R.ω P (φ h₁ * u); let c2 := (χ R.ω P (φ h₂ * u)).conj
          have hre : (ofReal (fun _ => a) 0 * c1 * (ofReal (fun _ => b) 0 * χ R.ω P (φ h₂ * u)).conj).re ≈q (a * b) * (c1 * c2).re :=
            ofReal_mul_conj_re a b c1 (χ R.ω P (φ h₂ * u))
          exact hre
      -- Swap `(x, u, h₁, h₂) → (h₁, h₂, x, u)`:
      have sw1 := rSum_eqv_congr (List.range P) fun x _ => rSum_swap (List.range P) Hlist (fun u h₁ =>
        rSum Hlist (fun h₂ => ((f ((x + h₁) % P) * f ((subMod P x u + h₁) % P)) *
          (f ((x + h₂) % P) * f ((subMod P x u + h₂) % P))) * (χ R.ω P (φ h₁ * u) * (χ R.ω P (φ h₂ * u)).conj).re))
      have sw2 := rSum_swap (List.range P) Hlist (fun x h₁ => rSum (List.range P) (fun u =>
        rSum Hlist (fun h₂ => ((f ((x + h₁) % P) * f ((subMod P x u + h₁) % P)) *
          (f ((x + h₂) % P) * f ((subMod P x u + h₂) % P))) * (χ R.ω P (φ h₁ * u) * (χ R.ω P (φ h₂ * u)).conj).re)))
      have sw3 := rSum_eqv_congr Hlist fun h₁ _ => rSum_eqv_congr (List.range P) fun x _ =>
        rSum_swap (List.range P) Hlist (fun u h₂ => ((f ((x + h₁) % P) * f ((subMod P x u + h₁) % P)) *
          (f ((x + h₂) % P) * f ((subMod P x u + h₂) % P))) * (χ R.ω P (φ h₁ * u) * (χ R.ω P (φ h₂ * u)).conj).re)
      have sw4 := rSum_eqv_congr Hlist fun h₁ _ => rSum_swap (List.range P) Hlist (fun x h₂ =>
        rSum (List.range P) (fun u => ((f ((x + h₁) % P) * f ((subMod P x u + h₁) % P)) *
          (f ((x + h₂) % P) * f ((subMod P x u + h₂) % P))) * (χ R.ω P (φ h₁ * u) * (χ R.ω P (φ h₂ * u)).conj).re))
      -- Reindex `(x, u) → (a, b)` for each `h₁, h₂ ∈ Hlist`:
      have hre_ab : ∀ h₁ ∈ Hlist, ∀ h₂ ∈ Hlist,
          rSum (List.range P) (fun x => rSum (List.range P) (fun u =>
            ((f ((x + h₁) % P) * f ((subMod P x u + h₁) % P)) *
             (f ((x + h₂) % P) * f ((subMod P x u + h₂) % P))) *
            (χ R.ω P (φ h₁ * u) * (χ R.ω P (φ h₂ * u)).conj).re)) ≈q
          rSum (List.range P) (fun a => rSum (List.range P) (fun b =>
            (diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b) *
            (χ R.ω P (φ h₁ * subMod P a b) * (χ R.ω P (φ h₂ * subMod P a b)).conj).re)) := by
        intro h₁ hh₁ h₂ hh₂
        have hh₁lt : h₁ < P := hH_lt h₁ hh₁
        have hh₂lt : h₂ < P := hH_lt h₂ hh₂
        have hshift_x := rSum_shift_range hPpos h₁ (fun a => rSum (List.range P) (fun b =>
          (diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b) *
          (χ R.ω P (φ h₁ * subMod P a b) * (χ R.ω P (φ h₂ * subMod P a b)).conj).re))
        refine QRat.eqv_trans (rSum_eqv_congr (List.range P) fun x hx => ?_) hshift_x
        have hxlt := List.mem_range.mp hx
        -- Inner reindex: `b = (subMod P x u + h₁) % P = subMod P ((x + h₁) % P) u`!
        have hb_sh := rSum_sub_range hPpos ((x + h₁) % P) (fun b =>
          (diffFunc P (subMod P h₂ h₁) f ((x + h₁) % P) * diffFunc P (subMod P h₂ h₁) f b) *
          (χ R.ω P (φ h₁ * subMod P ((x + h₁) % P) b) * (χ R.ω P (φ h₂ * subMod P ((x + h₁) % P) b)).conj).re)
        refine QRat.eqv_trans (rSum_eqv_congr (List.range P) fun u hu => ?_) hb_sh
        have hult := List.mem_range.mp hu
        have harg_b : (subMod P x u + h₁) % P = subMod P ((x + h₁) % P) u := by
          have h1 : addMod P ((subMod P x u + h₁) % P) u = (x + h₁) % P := by
            unfold addMod; rw [Nat.mod_add_mod]
            have hsw : subMod P x u + h₁ + u = (subMod P x u + u) + h₁ := by omega
            rw [hsw, Nat.add_mod (subMod P x u + u), show (subMod P x u + u) % P = x from addMod_subMod_cancel hPpos hxlt u, Nat.add_mod_mod]
          have h2 : addMod P (subMod P ((x + h₁) % P) u) u = (x + h₁) % P :=
            addMod_subMod_cancel hPpos (Nat.mod_lt _ hPpos) u
          exact addMod_cancel_right hPpos (Nat.mod_lt _ hPpos) (subMod_lt hPpos _ _) u (h1.trans h2.symm)
        have harg_x2 : ((x + h₁) % P + subMod P h₂ h₁) % P = (x + h₂) % P := by
          rw [add_mod_add_eq, Nat.add_assoc, Nat.add_mod x, show (h₁ + subMod P h₂ h₁) % P = h₂ from by
            rw [Nat.add_comm]; exact addMod_subMod_cancel hPpos hh₂lt h₁, Nat.mod_add_mod]
        have harg_b2 : (subMod P ((x + h₁) % P) u + subMod P h₂ h₁) % P = (subMod P x u + h₂) % P := by
          rw [← harg_b, add_mod_add_eq, Nat.add_assoc, Nat.add_mod (subMod P x u),
              show (h₁ + subMod P h₂ h₁) % P = h₂ from by rw [Nat.add_comm]; exact addMod_subMod_cancel hPpos hh₂lt h₁, Nat.mod_add_mod]
        have hsub_u : subMod P ((x + h₁) % P) (subMod P ((x + h₁) % P) u) = u := by
          have h1 := addMod_subMod_cancel hPpos (Nat.mod_lt (x + h₁) hPpos) (subMod P ((x + h₁) % P) u)
          have h2 : addMod P u (subMod P ((x + h₁) % P) u) = (x + h₁) % P := by
            rw [addMod_comm]; exact addMod_subMod_cancel hPpos (Nat.mod_lt (x + h₁) hPpos) u
          exact addMod_cancel_right hPpos (subMod_lt hPpos _ _) hult _ (h1.trans h2.symm)
        rw [harg_b, hsub_u]; unfold diffFunc; rw [harg_x2, harg_b2]
        let p1 := f ((x + h₁) % P); let p2 := f (subMod P ((x + h₁) % P) u)
        let q1 := f ((x + h₂) % P); let q2 := f ((subMod P x u + h₂) % P)
        apply QRat.eqv_mul_congr _ (QRat.eqv_refl _)
        unfold QRat.eqv
        change ((p1.num * p2.num) * (q1.num * q2.num)) * (((p1.den * q1.den) * (p2.den * q2.den) : Nat) : Int) =
          ((p1.num * q1.num) * (p2.num * q2.num)) * (((p1.den * p2.den) * (q1.den * q2.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans sw1 (QRat.eqv_trans sw2
        (QRat.eqv_trans sw3 (QRat.eqv_trans sw4 (rSum_eqv_congr Hlist fun h₁ hh₁ => rSum_eqv_congr Hlist fun h₂ hh₂ => hre_ab h₁ hh₁ h₂ hh₂))))))
    -- Expand `M_pair` similarly via `normSq_gSum_expand`:
    have hM_exp : M_pair ≈q rSum Hlist (fun h₁ => rSum Hlist (fun h₂ =>
        rSum (List.range P) (fun a => rSum (List.range P) (fun b =>
          (diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b) *
          (χ R.ω P (subMod P (φ h₁) (φ h₂) * a) * (χ R.ω P (subMod P (φ h₁) (φ h₂) * b)).conj).re)))) := by
      apply rSum_eqv_congr Hlist; intro h₁ _
      apply rSum_eqv_congr Hlist; intro h₂ _
      have e1 := normSq_gSum_expand (List.range P)
        (fun a => ofReal (diffFunc P (subMod P h₂ h₁) f) a * χ R.ω P (subMod P (φ h₁) (φ h₂) * a))
      refine QRat.eqv_trans e1 (rSum_eqv_congr (List.range P) fun a _ => rSum_eqv_congr (List.range P) fun b _ => ?_)
      let pa := diffFunc P (subMod P h₂ h₁) f a; let pb := diffFunc P (subMod P h₂ h₁) f b
      let c1 := χ R.ω P (subMod P (φ h₁) (φ h₂) * a)
      exact ofReal_mul_conj_re pa pb c1 (χ R.ω P (subMod P (φ h₁) (φ h₂) * b))
    -- Pointwise character difference: BOTH products approximate `χ(subMod P (φ h₁) (φ h₂) * subMod P a b)` within `2/E`, so their difference is `≤ 4/E`!
    have hpt4 : ∀ h₁ ∈ Hlist, ∀ h₂ ∈ Hlist, ∀ a ∈ List.range P, ∀ b ∈ List.range P,
        QRat.ofNat E * ((diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b) *
            (χ R.ω P (φ h₁ * subMod P a b) * (χ R.ω P (φ h₂ * subMod P a b)).conj).re -
          (diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b) *
            (χ R.ω P (subMod P (φ h₁) (φ h₂) * a) * (χ R.ω P (subMod P (φ h₁) (φ h₂) * b)).conj).re) ≤
        QRat.ofNat 4 := by
      intro h₁ _ h₂ _ a ha b hb
      let z_mid := χ R.ω P (subMod P (φ h₁) (φ h₂) * subMod P a b)
      let z1 := χ R.ω P (φ h₁ * subMod P a b) * (χ R.ω P (φ h₂ * subMod P a b)).conj
      let z2 := χ R.ω P (subMod P (φ h₁) (φ h₂) * a) * (χ R.ω P (subMod P (φ h₁) (φ h₂) * b)).conj
      have harg1 : subMod P (φ h₁ * subMod P a b) (φ h₂ * subMod P a b) = (subMod P (φ h₁) (φ h₂) * subMod P a b) % P := by
        rw [Nat.mul_comm (φ h₁), Nat.mul_comm (φ h₂), ← mul_subMod_mod hPpos (subMod P a b) (φ h₁) (φ h₂), Nat.mul_comm]
      have harg2 : subMod P (subMod P (φ h₁) (φ h₂) * a) (subMod P (φ h₁) (φ h₂) * b) = (subMod P (φ h₁) (φ h₂) * subMod P a b) % P := by
        rw [← mul_subMod_mod hPpos (subMod P (φ h₁) (φ h₂)) a b]
      have hz1_bd : QRat.ofNat (E * E) * (z1 - z_mid).normSq ≤ QRat.ofNat 4 := by
        have h1 := χ_mul_conj_sub_χ_subMod_normSq hP3 R (φ h₁ * subMod P a b) (φ h₂ * subMod P a b)
        have heq : χ R.ω P (subMod P (φ h₁ * subMod P a b) (φ h₂ * subMod P a b)) = z_mid := by
          unfold z_mid χ; rw [harg1, Nat.mod_mod]
        rw [heq] at h1
        have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) h1
        have hre : QRat.ofNat (E * E) * (QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq) ≈q
            QRat.ofNat 4 * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
          unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
          change (((E * E : Nat) : Int) * (4 * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
            (4 * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_trans (QRat.le_of_eqv_right h2 hre)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 4) R.pow_P_close) (QRat.mul_one_eqv _))
      have hz2_bd : QRat.ofNat (E * E) * (z2 - z_mid).normSq ≤ QRat.ofNat 4 := by
        have h1 := χ_mul_conj_sub_χ_subMod_normSq hP3 R (subMod P (φ h₁) (φ h₂) * a) (subMod P (φ h₁) (φ h₂) * b)
        have heq : χ R.ω P (subMod P (subMod P (φ h₁) (φ h₂) * a) (subMod P (φ h₁) (φ h₂) * b)) = z_mid := by
          unfold z_mid χ; rw [harg2, Nat.mod_mod]
        rw [heq] at h1
        have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) h1
        have hre : QRat.ofNat (E * E) * (QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq) ≈q
            QRat.ofNat 4 * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
          unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
          change (((E * E : Nat) : Int) * (4 * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
            (4 * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_trans (QRat.le_of_eqv_right h2 hre)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 4) R.pow_P_close) (QRat.mul_one_eqv _))
      have hdz_re : QRat.ofNat E * qAbs (z1.re - z2.re) ≤ QRat.ofNat 4 := by
        have hsp : z1 - z2 ≈g (z1 - z_mid) + (z_mid - z2) := by
          have qtel : ∀ u v m : QRat, u - v ≈q (u - m) + (m - v) := by
            intro u v m; unfold QRat.eqv
            change (u.num * (v.den : Int) - v.num * (u.den : Int)) * (((u.den * m.den) * (m.den * v.den) : Nat) : Int) =
              ((u.num * (m.den : Int) - m.num * (u.den : Int)) * ((m.den * v.den : Nat) : Int) +
                (m.num * (v.den : Int) - v.num * (m.den : Int)) * ((u.den * m.den : Nat) : Int)) * ((u.den * v.den : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact ⟨qtel _ _ _, qtel _ _ _⟩
        have hsym : (z_mid - z2).normSq ≈q (z2 - z_mid).normSq := by
          have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
            intro u v; unfold QRat.eqv
            change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) *
                (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
              ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) *
                (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
        have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) (normSq_add_le_two (z1 - z_mid) (z_mid - z2))
        have hbd16 : QRat.ofNat (E * E) * (z1 - z2).normSq ≤ QRat.ofNat 16 := by
          have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) htri
          have hdist : QRat.ofNat (E * E) * (QRat.ofInt 2 * (z1 - z_mid).normSq + QRat.ofInt 2 * (z_mid - z2).normSq) ≈q
              QRat.ofInt 2 * (QRat.ofNat (E * E) * (z1 - z_mid).normSq) + QRat.ofInt 2 * (QRat.ofNat (E * E) * (z2 - z_mid).normSq) := by
            have m1 := QRat.mul_add_eqv (QRat.ofNat (E * E)) (QRat.ofInt 2 * (z1 - z_mid).normSq) (QRat.ofInt 2 * (z_mid - z2).normSq)
            have m2 : ∀ W : QRat, QRat.ofNat (E * E) * (QRat.ofInt 2 * W) ≈q QRat.ofInt 2 * (QRat.ofNat (E * E) * W) := by
              intro W; unfold QRat.eqv QRat.ofNat QRat.ofInt
              change (((E * E : Nat) : Int) * (2 * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
                (2 * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
              simp only [Int.natCast_mul, Int.natCast_one]; grind
            exact QRat.eqv_trans m1 (QRat.eqv_add_congr (m2 _)
              (QRat.eqv_trans (m2 _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) hsym))))
          have hcomb := QRat.add_le_add
            (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hz1_bd)
            (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hz2_bd)
          exact QRat.le_trans (QRat.le_of_eqv_right h1 hdist) (QRat.le_trans hcomb (by decide))
        have hsq1 : (z1.re - z2.re) * (z1.re - z2.re) ≤ (z1 - z2).normSq := by
          unfold GaussRat.normSq
          exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
        have hsq2 := QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hsq1) hbd16
        have hrew : (QRat.ofNat E * qAbs (z1.re - z2.re)) * (QRat.ofNat E * qAbs (z1.re - z2.re)) ≈q
            QRat.ofNat (E * E) * ((z1.re - z2.re) * (z1.re - z2.re)) := by
          have h1 : (QRat.ofNat E * qAbs (z1.re - z2.re)) * (QRat.ofNat E * qAbs (z1.re - z2.re)) ≈q
              QRat.ofNat (E * E) * (qAbs (z1.re - z2.re) * qAbs (z1.re - z2.re)) := by
            unfold QRat.eqv QRat.ofNat; let x := qAbs (z1.re - z2.re)
            change (((E : Int) * x.num) * ((E : Int) * x.num)) * ((1 * (x.den * x.den) : Nat) : Int) =
              (((E * E : Nat) : Int) * (x.num * x.num)) * (((1 * x.den) * (1 * x.den) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          exact QRat.eqv_trans h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) (qAbs_sq_eqv _))
        have hnn : QRat.zero ≤ QRat.ofNat E * qAbs (z1.re - z2.re) := by
          have hq := qAbs_nonneg (z1.re - z2.re); let x := qAbs (z1.re - z2.re)
          change (0 : Int) * (x.den : Int) ≤ x.num * 1 at hq
          change (0 : Int) * ((1 * x.den : Nat) : Int) ≤ ((E : Int) * x.num) * 1
          have := Int.mul_nonneg (Int.natCast_nonneg E) (by omega : 0 ≤ x.num); omega
        exact qrat_le_of_sq_le hnn (by decide) (QRat.le_of_eqv_left hrew (QRat.le_of_eqv_right hsq2 (by decide)))
      let coef := diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b
      have hcoef : qAbs coef ≤ QRat.one :=
        qAbs_mul_le_one (diffFunc_unit (h := subMod P h₂ h₁) hPpos hf a (List.mem_range.mp ha))
          (diffFunc_unit (h := subMod P h₂ h₁) hPpos hf b (List.mem_range.mp hb))
      have hfac : coef * z1.re - coef * z2.re ≈q coef * (z1.re - z2.re) := QRat.eqv_symm (QRat.mul_sub_eqv coef z1.re z2.re)
      have hbd1 : coef * (z1.re - z2.re) ≤ qAbs (z1.re - z2.re) := by
        have h1 := QRat.le_of_eqv_right (le_qAbs (coef * (z1.re - z2.re))) (qAbs_mul_eqv _ _)
        exact QRat.le_trans h1 (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_right hcoef (qAbs_nonneg _)) (QRat.one_mul_eqv _))
      exact QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) hfac)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg E) hbd1)) hdz_re
    have hsum := rSum_le_of_le_const Hlist (fun h₁ hh₁ => rSum_le_of_le_const Hlist (fun h₂ hh₂ =>
      rSum_le_of_le_const (List.range P) (fun a ha => rSum_le_of_le_const (List.range P) (fun b hb => hpt4 h₁ hh₁ h₂ hh₂ a ha b hb))))
    simp only [List.length_range] at hsum
    have hpull : rSum Hlist (fun h₁ => rSum Hlist (fun h₂ => rSum (List.range P) (fun a => rSum (List.range P) (fun b =>
        QRat.ofNat E * ((diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b) *
            (χ R.ω P (φ h₁ * subMod P a b) * (χ R.ω P (φ h₂ * subMod P a b)).conj).re -
          (diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b) *
            (χ R.ω P (subMod P (φ h₁) (φ h₂) * a) * (χ R.ω P (subMod P (φ h₁) (φ h₂) * b)).conj).re))))) ≈q
        QRat.ofNat E * (rSum (List.range P) (fun x => rSum (List.range P) (fun u => (W_xu x u).normSq)) - M_pair) := by
      let A4 : Nat → Nat → Nat → Nat → QRat := fun h₁ h₂ a b =>
        (diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b) *
          (χ R.ω P (φ h₁ * subMod P a b) * (χ R.ω P (φ h₂ * subMod P a b)).conj).re
      let B4 : Nat → Nat → Nat → Nat → QRat := fun h₁ h₂ a b =>
        (diffFunc P (subMod P h₂ h₁) f a * diffFunc P (subMod P h₂ h₁) f b) *
          (χ R.ω P (subMod P (φ h₁) (φ h₂) * a) * (χ R.ω P (subMod P (φ h₁) (φ h₂) * b)).conj).re
      have s1 := rSum_eqv_congr Hlist fun h₁ _ => rSum_eqv_congr Hlist fun h₂ _ => rSum_eqv_congr (List.range P) fun a _ =>
        QRat.eqv_trans (rSum_mul_left (List.range P) (QRat.ofNat E) (fun b => A4 h₁ h₂ a b - B4 h₁ h₂ a b))
          (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) (rSum_sub (List.range P) (A4 h₁ h₂ a) (B4 h₁ h₂ a)))
      have s2 := rSum_eqv_congr Hlist fun h₁ _ => rSum_eqv_congr Hlist fun h₂ _ =>
        QRat.eqv_trans (rSum_mul_left (List.range P) (QRat.ofNat E) (fun a => rSum (List.range P) (A4 h₁ h₂ a) - rSum (List.range P) (B4 h₁ h₂ a)))
          (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) (rSum_sub (List.range P) (fun a => rSum (List.range P) (A4 h₁ h₂ a)) (fun a => rSum (List.range P) (B4 h₁ h₂ a))))
      have s3 := rSum_eqv_congr Hlist fun h₁ _ =>
        QRat.eqv_trans (rSum_mul_left Hlist (QRat.ofNat E) (fun h₂ => rSum (List.range P) (fun a => rSum (List.range P) (A4 h₁ h₂ a)) - rSum (List.range P) (fun a => rSum (List.range P) (B4 h₁ h₂ a))))
          (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) (rSum_sub Hlist (fun h₂ => rSum (List.range P) (fun a => rSum (List.range P) (A4 h₁ h₂ a))) (fun h₂ => rSum (List.range P) (fun a => rSum (List.range P) (B4 h₁ h₂ a)))))
      have s4 := QRat.eqv_trans (rSum_mul_left Hlist (QRat.ofNat E) (fun h₁ => rSum Hlist (fun h₂ => rSum (List.range P) (fun a => rSum (List.range P) (A4 h₁ h₂ a))) - rSum Hlist (fun h₂ => rSum (List.range P) (fun a => rSum (List.range P) (B4 h₁ h₂ a)))))
        (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) (rSum_sub Hlist (fun h₁ => rSum Hlist (fun h₂ => rSum (List.range P) (fun a => rSum (List.range P) (A4 h₁ h₂ a)))) (fun h₁ => rSum Hlist (fun h₂ => rSum (List.range P) (fun a => rSum (List.range P) (B4 h₁ h₂ a))))))
      have s5 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) (QRat.eqv_sub_congr (QRat.eqv_symm hW_exp) (QRat.eqv_symm hM_exp))
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans s3 (QRat.eqv_trans s4 s5)))
    have hHleP : Hlist.length ≤ P := by
      calc Hlist.length ≤ (List.range P).length := List.length_filter_le _ _
        _ = P := List.length_range
    have hrhs_le : QRat.ofNat Hlist.length * (QRat.ofNat Hlist.length * (QRat.ofNat P * (QRat.ofNat P * QRat.ofNat 4))) ≤
        QRat.ofNat (4 * P ^ 4) := by
      unfold QRat.ofNat
      change ((Hlist.length : Int) * ((Hlist.length : Int) * ((P : Int) * ((P : Int) * 4)))) * 1 ≤
        ((4 * P ^ 4 : Nat) : Int) * ((1 * (1 * (1 * (1 * 1))) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have hp4 : 4 * P ^ 4 = P * (P * (P * (P * 4))) := by simp [Nat.pow_succ]; grind
      have hm := Nat.mul_le_mul hHleP (Nat.mul_le_mul_right (P * (P * 4)) hHleP)
      have hmi := Int.ofNat_le.mpr hm; rw [← hp4] at hmi; simp only [Int.natCast_mul] at hmi; grind
    exact QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_symm hpull) hsum) hrhs_le
  -- Combine `hSap_lb`, `hCS1`, `hW_close` to get `P^4 ≤ (512 * K_u3^2) * M_pair`!
  have hM_lb : QRat.ofNat (P ^ 4) ≤ QRat.ofNat (512 * K_u3 * K_u3) * M_pair := by
    have hSap2 := qrat_sq_le_sq (qrat_ofNat_nonneg (P * P * P)) hSap_lb
    have hSap2' : QRat.ofNat (P ^ 6) ≤ QRat.ofNat (256 * K_u3 * K_u3) * (S_ap * S_ap) := by
      have hp6 : P ^ 6 = (P * P * P) * (P * P * P) := by simp [Nat.pow_succ]; grind
      rw [hp6]
      have hL : QRat.ofNat ((P * P * P) * (P * P * P)) ≈q QRat.ofNat (P * P * P) * QRat.ofNat (P * P * P) := by
        unfold QRat.eqv QRat.ofNat; change (((P * P * P) * (P * P * P) : Nat) : Int) * ((1 * 1 : Nat) : Int) =
          (((P * P * P : Nat) : Int) * ((P * P * P : Nat) : Int)) * 1; simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hR : (QRat.ofNat (16 * K_u3) * S_ap) * (QRat.ofNat (16 * K_u3) * S_ap) ≈q
          QRat.ofNat (256 * K_u3 * K_u3) * (S_ap * S_ap) := by
        unfold QRat.eqv QRat.ofNat
        change ((((16 * K_u3 : Nat) : Int) * S_ap.num) * (((16 * K_u3 : Nat) : Int) * S_ap.num)) * ((1 * (S_ap.den * S_ap.den) : Nat) : Int) =
          (((256 * K_u3 * K_u3 : Nat) : Int) * (S_ap.num * S_ap.num)) * (((1 * S_ap.den) * (1 * S_ap.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left (QRat.eqv_symm hL) (QRat.le_of_eqv_right hSap2 hR)
    have hW_lb := QRat.le_trans hSap2' (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (256 * K_u3 * K_u3)) hCS1)
    let Wsum := rSum (List.range P) (fun x => rSum (List.range P) (fun u => (W_xu x u).normSq))
    have hW_lb2 : QRat.ofNat (P ^ 4) ≤ QRat.ofNat (256 * K_u3 * K_u3) * Wsum := by
      have hp6 : P ^ 6 = P ^ 4 * (P * P) := by
        have : P * P = P ^ 2 := by simp [Nat.pow_succ]
        rw [this, ← Nat.pow_add]
      rw [hp6] at hW_lb
      change ((P ^ 4 * (P * P) : Nat) : Int) * ((1 * (1 * Wsum.den) : Nat) : Int) ≤
        (((256 * K_u3 * K_u3 : Nat) : Int) * (((P * P : Nat) : Int) * Wsum.num)) * 1 at hW_lb
      change ((P ^ 4 : Nat) : Int) * ((1 * Wsum.den : Nat) : Int) ≤ (((256 * K_u3 * K_u3 : Nat) : Int) * Wsum.num) * 1
      have hP2_pos : (0 : Int) < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
      simp only [Int.natCast_mul, Int.natCast_one] at hW_lb ⊢
      have h1 : ((P : Int) * (P : Int)) * (((P ^ 4 : Nat) : Int) * (Wsum.den : Int)) ≤
          ((P : Int) * (P : Int)) * ((256 * (K_u3 : Int) * (K_u3 : Int)) * Wsum.num) := by grind
      have hres := Int.le_of_mul_le_mul_left h1 hP2_pos
      grind
    -- Now subtract the `4 P⁴ / E` error! Note `2048 * K_u3² ≤ E`!
    have herr_le : 2048 * K_u3 * K_u3 ≤ E := by
      have hK4 : K_u3 * K_u3 ≤ K_u3 ^ 4 := by
        have h1 : K_u3 * K_u3 = K_u3 ^ 2 := by simp [Nat.pow_succ]
        rw [h1]; exact Nat.pow_le_pow_right hK (by decide : 2 ≤ 4)
      have hpos : 1 ≤ P ^ 9 * 5 ^ P := Nat.mul_pos (Nat.pow_pos hPpos) (Nat.pow_pos (by decide))
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 2048 ≤ 2 ^ 12) hpos) hK4
      have h2 : 2048 * K_u3 * K_u3 ≤ 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 := by grind
      omega
    change ((P ^ 4 : Nat) : Int) * ((1 * Wsum.den : Nat) : Int) ≤ (((256 * K_u3 * K_u3 : Nat) : Int) * Wsum.num) * 1 at hW_lb2
    change ((E : Int) * (Wsum.num * (M_pair.den : Int) - M_pair.num * (Wsum.den : Int))) * 1 ≤
      ((4 * P ^ 4 : Nat) : Int) * ((1 * (Wsum.den * M_pair.den) : Nat) : Int) at hW_close
    change ((P ^ 4 : Nat) : Int) * ((1 * M_pair.den : Nat) : Int) ≤ (((512 * K_u3 * K_u3 : Nat) : Int) * M_pair.num) * 1
    have hWd := QRat.den_int_pos Wsum; have hMd := QRat.den_int_pos M_pair
    have hEint : (0 : Int) < (E : Int) := by omega
    simp only [Int.natCast_mul, Int.natCast_one] at hW_lb2 hW_close ⊢
    have hK_nn : (0 : Int) ≤ (K_u3 : Int) := Int.natCast_nonneg K_u3
    have h1 := Int.mul_le_mul_of_nonneg_left hW_close (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 512) hK_nn) hK_nn)
    have h2 := Int.mul_le_mul_of_nonneg_left hW_lb2 (Int.mul_nonneg (Int.le_of_lt hEint) (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (Int.le_of_lt hMd)))
    have h3 : (2048 * (K_u3 : Int) * (K_u3 : Int)) * ((P ^ 4 : Nat) : Int) ≤ (E : Int) * ((P ^ 4 : Nat) : Int) := by
      have ha : 2048 * (K_u3 : Int) * (K_u3 : Int) ≤ (E : Int) := by
        have := Int.ofNat_le.mpr herr_le; simp only [Int.natCast_mul] at this; exact this
      exact Int.mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg (P ^ 4))
    have h4 := Int.mul_le_mul_of_nonneg_right h3 (Int.mul_nonneg (Int.le_of_lt hWd) (Int.le_of_lt hMd))
    have h5 : (E : Int) * (((P ^ 4 : Nat) : Int) * (M_pair.den : Int)) * (Wsum.den : Int) ≤
        (E : Int) * ((512 * (K_u3 : Int) * (K_u3 : Int)) * M_pair.num) * (Wsum.den : Int) := by grind
    have h6 := Int.le_of_mul_le_mul_right h5 hWd
    have h7 := Int.le_of_mul_le_mul_left h6 hEint
    grind
  -- Step 3D: Group `M_pair` by `(d, ξ) ∈ [0, P)²` and apply Cauchy–Schwarz #2 + Parseval!
  let pairs : List (Nat × Nat) := (List.range P).flatMap (fun d => (List.range P).map (fun ξ => (d, ξ)))
  let N_cnt : Nat × Nat → Nat := fun p =>
    (FSet.filter (fun q : Nat × Nat => decide (subMod P q.2 q.1 = p.1 ∧ subMod P (φ q.1) (φ q.2) = p.2)) (FSet.prod H H)).card
  -- Identity 1: `M_pair ≈q rSum pairs (fun p => QRat.ofNat (N_cnt p) * v p.1 p.2)`.
  have hM_group : M_pair ≈q rSum pairs (fun p => QRat.ofNat (N_cnt p) * v p.1 p.2) := by
    -- Express `N_cnt p` as double `rSum` of indicators over `Hlist × Hlist`!
    have hN_eq : ∀ p : Nat × Nat, QRat.ofNat (N_cnt p) ≈q
        rSum Hlist (fun h₁ => rSum Hlist (fun h₂ =>
          if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then QRat.one else QRat.zero)) := by
      intro p
      have hcard : N_cnt p = natSum Hlist (fun h₁ => natSum Hlist (fun h₂ =>
          if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then 1 else 0)) := by
        dsimp only [N_cnt]
        rw [← FSet.sum_indicator_eq_card_filter, fset_sum_prod]
        rw [← natSum_eq_fset_sum H]
        have hcongr : ∀ (l : List Nat) (f₁ f₂ : Nat → Nat), (∀ x ∈ l, f₁ x = f₂ x) → natSum l f₁ = natSum l f₂ := by
          intro l f₁ f₂ h; induction l with
          | nil => rfl
          | cons a as ih => simp only [natSum, h a (by simp), ih (fun z hz => h z (by simp [hz]))]
        apply hcongr Hlist; intro h₁ _; rw [← natSum_eq_fset_sum H]
        apply hcongr Hlist; intro h₂ _
        by_cases hcond : subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 <;> simp [hcond]
      rw [hcard]
      have hnat_rSum : ∀ (l : List Nat) (g : Nat → Nat), QRat.ofNat (natSum l g) ≈q rSum l (fun x => QRat.ofNat (g x)) := by
        intro l g; induction l with
        | nil => simp [natSum, rSum]; decide
        | cons a as ih =>
          simp only [natSum, rSum]
          have h1 : QRat.ofNat (g a + natSum as g) ≈q QRat.ofNat (g a) + QRat.ofNat (natSum as g) := by
            unfold QRat.eqv QRat.ofNat
            change ((g a + natSum as g : Nat) : Int) * ((1 * 1 : Nat) : Int) =
              ((g a : Int) * 1 + (natSum as g : Int) * 1) * 1
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; omega
          exact QRat.eqv_trans h1 (QRat.eqv_add_congr (QRat.eqv_refl _) ih)
      have s1 := hnat_rSum Hlist (fun h₁ => natSum Hlist (fun h₂ => if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then 1 else 0))
      have s2 : rSum Hlist (fun h₁ => QRat.ofNat (natSum Hlist (fun h₂ => if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then 1 else 0))) ≈q
          rSum Hlist (fun h₁ => rSum Hlist (fun h₂ => if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then QRat.one else QRat.zero)) :=
        rSum_eqv_congr Hlist fun h₁ _ =>
          QRat.eqv_trans (hnat_rSum Hlist (fun h₂ => if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then 1 else 0))
            (rSum_eqv_congr Hlist fun h₂ _ => by
              by_cases hc : subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2
              · simp only [hc]; decide
              · simp only [hc, ite_false]; decide)
      exact QRat.eqv_trans s1 s2
    have h1 := rSum_eqv_congr pairs fun p _ => QRat.eqv_mul_congr (hN_eq p) (QRat.eqv_refl (v p.1 p.2))
    have h2 := rSum_eqv_congr pairs fun p _ => by
      have t1 := QRat.mul_comm_eqv (rSum Hlist (fun h₁ => rSum Hlist (fun h₂ =>
        if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then QRat.one else QRat.zero))) (v p.1 p.2)
      have t2 := QRat.eqv_symm (rSum_mul_left Hlist (v p.1 p.2) (fun h₁ => rSum Hlist (fun h₂ =>
        if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then QRat.one else QRat.zero)))
      have t3 := rSum_eqv_congr Hlist fun h₁ _ => QRat.eqv_symm (rSum_mul_left Hlist (v p.1 p.2)
        (fun h₂ => if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then QRat.one else QRat.zero))
      exact QRat.eqv_trans t1 (QRat.eqv_trans t2 t3)
    have h3 := rSum_swap pairs Hlist (fun p h₁ => rSum Hlist (fun h₂ =>
      v p.1 p.2 * (if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then QRat.one else QRat.zero)))
    have h4 := rSum_eqv_congr Hlist fun h₁ _ => rSum_swap pairs Hlist (fun p h₂ =>
      v p.1 p.2 * (if subMod P h₂ h₁ = p.1 ∧ subMod P (φ h₁) (φ h₂) = p.2 then QRat.one else QRat.zero))
    -- Evaluate `rSum pairs (fun p => v p.1 p.2 * indicator (p = (d*, ξ*))) = v d* ξ*`!
    have hpairs_nd : pairs.Nodup := by
      dsimp only [pairs]
      have hgen : ∀ l : List Nat, l.Nodup → (l.flatMap (fun d => (List.range P).map (fun ξ => (d, ξ)))).Nodup := by
        intro l hnd; induction l with
        | nil => simp
        | cons a as ih =>
          have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ih hnd', ?_⟩
          · have haux : ∀ m : List Nat, m.Nodup → (m.map (fun ξ => (a, ξ))).Nodup := by
              intro m hm; induction m with
              | nil => simp
              | cons b bs ihb =>
                have ⟨hnb, hndb⟩ := List.nodup_cons.mp hm
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨fun hmem => ?_, ihb hndb⟩
                rw [List.mem_map] at hmem; obtain ⟨c, hc, hca⟩ := hmem
                have : c = b := congrArg Prod.snd hca; subst this; exact hnb hc
            exact haux (List.range P) List.nodup_range
          · intro x hx y hy heq; subst heq
            rw [List.mem_map] at hx; obtain ⟨ξ, _, rfl⟩ := hx
            rw [List.mem_flatMap] at hy; obtain ⟨d, hd, hmem⟩ := hy
            rw [List.mem_map] at hmem; obtain ⟨ξ', _, he⟩ := hmem
            have : d = a := congrArg Prod.fst he; subst this; exact hna hd
      exact hgen (List.range P) List.nodup_range
    have hdelta_pair : ∀ (p0 : Nat × Nat), p0.1 < P → p0.2 < P →
        rSum pairs (fun p => v p.1 p.2 * (if p0.1 = p.1 ∧ p0.2 = p.2 then QRat.one else QRat.zero)) ≈q v p0.1 p0.2 := by
      intro p0 h1lt h2lt
      have hmem : p0 ∈ pairs := by
        dsimp only [pairs]; rw [List.mem_flatMap]
        exact ⟨p0.1, List.mem_range.mpr h1lt, List.mem_map.mpr ⟨p0.2, List.mem_range.mpr h2lt, rfl⟩⟩
      have hgen : ∀ (l : List (Nat × Nat)), l.Nodup → p0 ∈ l →
          rSum l (fun p => v p.1 p.2 * (if p0.1 = p.1 ∧ p0.2 = p.2 then QRat.one else QRat.zero)) ≈q v p0.1 p0.2 := by
        intro l hnd hm; induction l with
        | nil => simp at hm
        | cons x xs ih =>
          have ⟨hnx, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [rSum]
          by_cases hxp : p0 = x
          · subst hxp
            have htail : rSum xs (fun p => v p.1 p.2 * (if p0.1 = p.1 ∧ p0.2 = p.2 then QRat.one else QRat.zero)) ≈q QRat.zero := by
              have h0 : ∀ p ∈ xs, v p.1 p.2 * (if p0.1 = p.1 ∧ p0.2 = p.2 then QRat.one else QRat.zero) ≈q QRat.zero := by
                intro p hp
                have hne : ¬ (p0.1 = p.1 ∧ p0.2 = p.2) := by
                  rintro ⟨e1, e2⟩; exact hnx (by have : p0 = p := Prod.ext e1 e2; rwa [this])
                simp only [hne, ite_false]
                unfold QRat.eqv QRat.zero; change ((v p.1 p.2).num * 0) * 1 = 0 * (((v p.1 p.2).den * 1 : Nat) : Int); grind
              have t1 := rSum_eqv_congr xs h0
              have t2 := rSum_const xs QRat.zero
              have t3 : QRat.ofNat xs.length * QRat.zero ≈q QRat.zero := by
                unfold QRat.eqv QRat.ofNat QRat.zero; change ((xs.length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
              exact QRat.eqv_trans t1 (QRat.eqv_trans t2 t3)
            simp only [and_self, ite_true]
            exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.mul_one_eqv _) htail) (QRat.add_zero_eqv _)
          · have hm' : p0 ∈ xs := by simp only [List.mem_cons] at hm; rcases hm with rfl | h; exact absurd rfl hxp; exact h
            have hne : ¬ (p0.1 = x.1 ∧ p0.2 = x.2) := by rintro ⟨e1, e2⟩; exact hxp (Prod.ext e1 e2)
            simp only [hne, ite_false]
            have h0 : v x.1 x.2 * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.zero; change ((v x.1 x.2).num * 0) * 1 = 0 * (((v x.1 x.2).den * 1 : Nat) : Int); grind
            exact QRat.eqv_trans (QRat.eqv_add_congr h0 (ih hnd' hm')) (QRat.zero_add_eqv _)
      exact hgen pairs hpairs_nd hmem
    have h5 := rSum_eqv_congr Hlist fun h₁ _ => rSum_eqv_congr Hlist fun h₂ _ =>
      hdelta_pair (subMod P h₂ h₁, subMod P (φ h₁) (φ h₂)) (subMod_lt hPpos _ _) (subMod_lt hPpos _ _)
    exact QRat.eqv_symm (QRat.eqv_trans h1 (QRat.eqv_trans h2 (QRat.eqv_trans h3 (QRat.eqv_trans h4 h5))))
  -- Identity 2: `rSum pairs (fun p => QRat.ofNat (N_cnt p) * QRat.ofNat (N_cnt p)) ≈q QRat.ofNat (modEnergy P H φ)`!
  have hN2_eq_energy : rSum pairs (fun p => QRat.ofNat (N_cnt p) * QRat.ofNat (N_cnt p)) ≈q QRat.ofNat (modEnergy P H φ) := by
    have hnat : natSum pairs (fun p => N_cnt p * N_cnt p) = modEnergy P H φ := by
      -- Express `modEnergy P H φ` as the cardinality of `{((h₁, h₄), (h₂, h₃)) ∈ H⁴ : h₂ - h₁ = h₄ - h₃ ∧ φ h₁ - φ h₂ = φ h₃ - φ h₄}`!
      let Q4 := FSet.prod (FSet.prod H H) (FSet.prod H H)
      let fiber : Nat × Nat → FSet ((Nat × Nat) × (Nat × Nat)) := fun p =>
        FSet.filter (fun q : (Nat × Nat) × (Nat × Nat) =>
          decide (subMod P q.1.2 q.1.1 = p.1 ∧ subMod P (φ q.1.1) (φ q.1.2) = p.2 ∧
                  subMod P q.2.2 q.2.1 = p.1 ∧ subMod P (φ q.2.1) (φ q.2.2) = p.2)) Q4
      have hfib_card : ∀ p : Nat × Nat, N_cnt p * N_cnt p = (fiber p).card := by
        intro p
        let F := FSet.filter (fun q : Nat × Nat => decide (subMod P q.2 q.1 = p.1 ∧ subMod P (φ q.1) (φ q.2) = p.2)) (FSet.prod H H)
        change F.card * F.card = (fiber p).card
        rw [← FSet.card_prod]
        apply FSet.card_eq_card_of_equiv; intro ⟨q₁, q₂⟩
        simp only [FSet.mem_prod, FSet.mem_filter, F, fiber, Q4, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hq₁, h1, h2⟩, ⟨hq₂, h3, h4⟩⟩; exact ⟨⟨hq₁, hq₂⟩, h1, h2, h3, h4⟩
        · rintro ⟨⟨hq₁, hq₂⟩, h1, h2, h3, h4⟩; exact ⟨⟨hq₁, h1, h2⟩, ⟨hq₂, h3, h4⟩⟩
      -- Sum of `(fiber p).card` over `p ∈ pairs` = cardinality of `E_sub` (by swapping sum with `Q4`)!
      let E_sub := FSet.filter (fun q : (Nat × Nat) × (Nat × Nat) =>
        decide (subMod P q.1.2 q.1.1 = subMod P q.2.2 q.2.1 ∧
                subMod P (φ q.1.1) (φ q.1.2) = subMod P (φ q.2.1) (φ q.2.2))) Q4
      have hsum_eq : natSum pairs (fun p => (fiber p).card) = E_sub.card := by
        -- Use `FSet.ofList pairs` (`pairs.Nodup`!):
        have hpairs_nd : pairs.Nodup := by
          dsimp only [pairs]
          have hgen : ∀ l : List Nat, l.Nodup → (l.flatMap (fun d => (List.range P).map (fun ξ => (d, ξ)))).Nodup := by
            intro l hnd; induction l with
            | nil => simp
            | cons a as ih =>
              have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
              simp only [List.flatMap_cons, List.nodup_append]
              refine ⟨?_, ih hnd', ?_⟩
              · have haux : ∀ m : List Nat, m.Nodup → (m.map (fun ξ => (a, ξ))).Nodup := by
                  intro m hm; induction m with
                  | nil => simp
                  | cons b bs ihb =>
                    have ⟨hnb, hndb⟩ := List.nodup_cons.mp hm
                    simp only [List.map_cons, List.nodup_cons]
                    refine ⟨fun hmem => ?_, ihb hndb⟩
                    rw [List.mem_map] at hmem; obtain ⟨c, hc, hca⟩ := hmem
                    have : c = b := congrArg Prod.snd hca; subst this; exact hnb hc
                exact haux (List.range P) List.nodup_range
              · intro x hx y hy heq; subst heq
                rw [List.mem_map] at hx; obtain ⟨ξ, _, rfl⟩ := hx
                rw [List.mem_flatMap] at hy; obtain ⟨d, hd, hmem⟩ := hy
                rw [List.mem_map] at hmem; obtain ⟨ξ', _, he⟩ := hmem
                have : d = a := congrArg Prod.fst he; subst this; exact hna hd
          exact hgen (List.range P) List.nodup_range
        let PSet : FSet (Nat × Nat) := ⟨pairs, hpairs_nd⟩
        change natSum PSet.elems (fun p => (fiber p).card) = E_sub.card
        rw [natSum_eq_fset_sum PSet]
        rw [FSet.sum_congr (fun p _ => (FSet.sum_indicator_eq_card_filter _ _).symm), FSet.sum_comm]
        rw [← FSet.sum_indicator_eq_card_filter]
        apply FSet.sum_congr; intro q _
        by_cases hc : subMod P q.1.2 q.1.1 = subMod P q.2.2 q.2.1 ∧
            subMod P (φ q.1.1) (φ q.1.2) = subMod P (φ q.2.1) (φ q.2.2)
        · have hdec : decide (subMod P q.1.2 q.1.1 = subMod P q.2.2 q.2.1 ∧
              subMod P (φ q.1.1) (φ q.1.2) = subMod P (φ q.2.1) (φ q.2.2)) = true := decide_eq_true hc
          rw [hdec]; simp only [ite_true]
          let p0 := (subMod P q.1.2 q.1.1, subMod P (φ q.1.1) (φ q.1.2))
          have hp0_mem : p0 ∈ PSet := by
            change p0 ∈ pairs; dsimp only [pairs]; rw [List.mem_flatMap]
            exact ⟨p0.1, List.mem_range.mpr (subMod_lt hPpos _ _),
              List.mem_map.mpr ⟨p0.2, List.mem_range.mpr (subMod_lt hPpos _ _), rfl⟩⟩
          have h1 : PSet.sum (fun p => if decide (subMod P q.1.2 q.1.1 = p.1 ∧ subMod P (φ q.1.1) (φ q.1.2) = p.2 ∧
              subMod P q.2.2 q.2.1 = p.1 ∧ subMod P (φ q.2.1) (φ q.2.2) = p.2) = true then 1 else 0) =
              PSet.sum (fun p => if decide (p = p0) = true then 1 else 0) := by
            apply FSet.sum_congr; intro p _
            by_cases hpeq : p = p0
            · subst hpeq; simp [p0, hc.1, hc.2]
            · have hnot : ¬ (subMod P q.1.2 q.1.1 = p.1 ∧ subMod P (φ q.1.1) (φ q.1.2) = p.2 ∧
                  subMod P q.2.2 q.2.1 = p.1 ∧ subMod P (φ q.2.1) (φ q.2.2) = p.2) := by
                rintro ⟨e1, e2, _, _⟩; exact hpeq (Prod.ext e1.symm e2.symm)
              simp [hpeq, hnot]
          rw [h1, FSet.sum_indicator_eq_card_filter]
          have hsing : (FSet.filter (fun p => decide (p = p0)) PSet).card = 1 := by
            have hle1 : (FSet.filter (fun p => decide (p = p0)) PSet).card ≤ (FSet.singleton p0).card :=
              FSet.card_le_card_of_subset (fun p hp => by
                rw [FSet.mem_filter] at hp; rw [FSet.mem_singleton]; simpa using hp.2)
            have hle2 : (FSet.singleton p0).card ≤ (FSet.filter (fun p => decide (p = p0)) PSet).card :=
              FSet.card_le_card_of_subset (fun p hp => by
                rw [FSet.mem_singleton] at hp; subst hp; rw [FSet.mem_filter]; exact ⟨hp0_mem, by simp⟩)
            rw [FSet.card_singleton] at hle1 hle2; omega
          exact hsing
        · have hdec : decide (subMod P q.1.2 q.1.1 = subMod P q.2.2 q.2.1 ∧
              subMod P (φ q.1.1) (φ q.1.2) = subMod P (φ q.2.1) (φ q.2.2)) = false := decide_eq_false hc
          rw [hdec]; simp only [Bool.false_eq_true, ite_false]
          have h0 : PSet.sum (fun p => if decide (subMod P q.1.2 q.1.1 = p.1 ∧ subMod P (φ q.1.1) (φ q.1.2) = p.2 ∧
              subMod P q.2.2 q.2.1 = p.1 ∧ subMod P (φ q.2.1) (φ q.2.2) = p.2) = true then 1 else 0) =
              PSet.sum (fun _ => 0) := by
            apply FSet.sum_congr; intro p _
            have hnot : ¬ (subMod P q.1.2 q.1.1 = p.1 ∧ subMod P (φ q.1.1) (φ q.1.2) = p.2 ∧
                subMod P q.2.2 q.2.1 = p.1 ∧ subMod P (φ q.2.1) (φ q.2.2) = p.2) := by
              rintro ⟨e1, e2, e3, e4⟩; exact hc ⟨e1.trans e3.symm, e2.trans e4.symm⟩
            simp [hnot]
          rw [h0, FSet.sum_const, Nat.mul_zero]
      -- Bijection `((h₁, h₂), (h₃, h₄)) ↦ ((h₁, h₄), (h₂, h₃))` proves `E_sub.card = modEnergy P H φ`!
      have hbi : E_sub.card = modEnergy P H φ := by
        let σ : (Nat × Nat) × (Nat × Nat) → (Nat × Nat) × (Nat × Nat) :=
          fun q => ((q.1.1, q.2.2), (q.1.2, q.2.1))
        have hiff : ∀ a b c d : Nat, subMod P b a = subMod P d c ↔ (a + d) % P = (b + c) % P := by
          intro a b c d
          have hsub_add_c : ∀ x y z : Nat, addMod P (subMod P y x) (x + z) = (y + z) % P := by
            intro x y z
            have h1 : addMod P (subMod P y x) (x + z) = addMod P (addMod P (subMod P y x) x) z := by
              unfold addMod; rw [Nat.mod_add_mod, Nat.add_assoc]
            have hcan : addMod P (subMod P y x) x = y % P := by
              rw [subMod_eq_addMod_negMod, addMod_assoc, addMod_comm P (negMod P x) x, addMod_negMod_self hPpos x]
              unfold addMod; simp
            rw [h1, hcan, addMod_mod_left]; rfl
          have hl : addMod P (subMod P b a) (a + c) = (b + c) % P := hsub_add_c a b c
          have hr : addMod P (subMod P d c) (a + c) = (a + d) % P := by
            rw [Nat.add_comm a c, hsub_add_c c d a, Nat.add_comm d a]
          constructor
          · intro h
            have h1 := congrArg (fun u => addMod P u (a + c)) h
            rw [hl, hr] at h1; exact h1.symm
          · intro h
            have h1 : addMod P (subMod P b a) (a + c) = addMod P (subMod P d c) (a + c) := by
              rw [hl, hr]; exact h.symm
            exact addMod_cancel_right hPpos (subMod_lt hPpos _ _) (subMod_lt hPpos _ _) (a + c) h1
        have hle1 : E_sub.card ≤ modEnergy P H φ := by
          unfold modEnergy
          apply FSet.card_le_of_inj σ
          · intro q hq
            rw [FSet.mem_filter, FSet.mem_prod, FSet.mem_prod, FSet.mem_prod] at hq
            obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hcond⟩ := hq
            rw [decide_eq_true_eq] at hcond
            rw [FSet.mem_filter, FSet.mem_prod, FSet.mem_prod, FSet.mem_prod]
            refine ⟨⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩, decide_eq_true ⟨(hiff q.1.1 q.1.2 q.2.1 q.2.2).mp hcond.1, ?_⟩⟩
            dsimp only [σ]
            exact ((hiff (φ q.1.2) (φ q.1.1) (φ q.2.2) (φ q.2.1)).mp hcond.2).symm
          · intro q₁ q₂ _ _ h; dsimp only [σ] at h
            rcases q₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases q₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
            cases h; rfl
        have hle2 : modEnergy P H φ ≤ E_sub.card := by
          unfold modEnergy
          apply FSet.card_le_of_inj (fun q : (Nat × Nat) × (Nat × Nat) => ((q.1.1, q.2.1), (q.2.2, q.1.2)))
          · intro q hq
            rw [FSet.mem_filter, FSet.mem_prod, FSet.mem_prod, FSet.mem_prod] at hq
            obtain ⟨⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩, hcond⟩ := hq
            rw [decide_eq_true_eq] at hcond
            rw [FSet.mem_filter, FSet.mem_prod, FSet.mem_prod, FSet.mem_prod]
            refine ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, decide_eq_true ⟨(hiff q.1.1 q.2.1 q.2.2 q.1.2).mpr hcond.1, ?_⟩⟩
            apply (hiff (φ q.2.1) (φ q.1.1) (φ q.1.2) (φ q.2.2)).mpr
            exact hcond.2.symm
          · intro q₁ q₂ _ _ h
            rcases q₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases q₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
            cases h; rfl
        omega
      have hcongr : natSum pairs (fun p => N_cnt p * N_cnt p) = natSum pairs (fun p => (fiber p).card) := by
        have hgen : ∀ l : List (Nat × Nat), natSum l (fun p => N_cnt p * N_cnt p) = natSum l (fun p => (fiber p).card) := by
          intro l; induction l with
          | nil => rfl
          | cons a as ih => simp only [natSum, hfib_card a, ih]
        exact hgen pairs
      omega
    rw [← hnat]
    have hgen : ∀ l : List (Nat × Nat), rSum l (fun p => QRat.ofNat (N_cnt p) * QRat.ofNat (N_cnt p)) ≈q
        QRat.ofNat (natSum l (fun p => N_cnt p * N_cnt p)) := by
      intro l; induction l with
      | nil => simp [rSum, natSum]; decide
      | cons a as ih =>
        simp only [rSum, natSum]
        have h1 : QRat.ofNat (N_cnt a) * QRat.ofNat (N_cnt a) ≈q QRat.ofNat (N_cnt a * N_cnt a) := by
          unfold QRat.eqv QRat.ofNat; change ((N_cnt a : Int) * (N_cnt a : Int)) * 1 =
            ((N_cnt a * N_cnt a : Nat) : Int) * ((1 * 1 : Nat) : Int); simp only [Int.natCast_mul, Int.natCast_one]; grind
        have h2 := QRat.eqv_add_congr h1 ih
        have h3 : QRat.ofNat (N_cnt a * N_cnt a) + QRat.ofNat (natSum as (fun p => N_cnt p * N_cnt p)) ≈q
            QRat.ofNat (N_cnt a * N_cnt a + natSum as (fun p => N_cnt p * N_cnt p)) := by
          unfold QRat.eqv QRat.ofNat
          change (((N_cnt a * N_cnt a : Nat) : Int) * 1 + ((natSum as (fun p => N_cnt p * N_cnt p) : Nat) : Int) * 1) * 1 =
            (((N_cnt a * N_cnt a + natSum as (fun p => N_cnt p * N_cnt p) : Nat) : Int)) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; omega
        exact QRat.eqv_trans h2 h3
    exact hgen pairs
  -- Identity 3: `rSum pairs (fun p => v p.1 p.2 * v p.1 p.2) ≤ 2 * P^5` (from `v ≤ P²` and Parseval `∑_ξ v d ξ ≤ 2 P²`)!
  have hv2_pairs_ub : rSum pairs (fun p => v p.1 p.2 * v p.1 p.2) ≤ QRat.ofNat (2 * P ^ 5) := by
    have hflat : rSum pairs (fun p => v p.1 p.2 * v p.1 p.2) ≈q
        rSum (List.range P) (fun d => rSum (List.range P) (fun ξ => v d ξ * v d ξ)) := by
      dsimp only [pairs]
      have hgen : ∀ l : List Nat, rSum (l.flatMap (fun d => (List.range P).map (fun ξ => (d, ξ)))) (fun p => v p.1 p.2 * v p.1 p.2) ≈q
          rSum l (fun d => rSum (List.range P) (fun ξ => v d ξ * v d ξ)) := by
        intro l; induction l with
        | nil => simp [rSum]; exact QRat.eqv_refl _
        | cons a as ih =>
          simp only [List.flatMap_cons, rSum]
          have h1 := rSum_append ((List.range P).map (fun ξ => (a, ξ))) (as.flatMap (fun d => (List.range P).map (fun ξ => (d, ξ)))) (fun p => v p.1 p.2 * v p.1 p.2)
          rw [rSum_map] at h1
          exact QRat.eqv_trans h1 (QRat.eqv_add_congr (QRat.eqv_refl _) ih)
      exact hgen (List.range P)
    have hinner : ∀ d ∈ List.range P, rSum (List.range P) (fun ξ => v d ξ * v d ξ) ≤ QRat.ofNat (2 * P ^ 4) := by
      intro d _
      have ht : ∀ ξ ∈ List.range P, v d ξ * v d ξ ≤ QRat.ofNat (P * P) * v d ξ := fun ξ _ =>
        QRat.mul_le_mul_of_nonneg_right (hv_le_P2 d ξ) (GaussRat.normSq_nonneg _)
      have hs := QRat.le_of_eqv_right (rSum_le_rSum (List.range P) ht) (rSum_mul_left (List.range P) (QRat.ofNat (P * P)) (v d))
      have hm := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P)) (hpars_v d)
      exact QRat.le_trans hs (QRat.le_of_eqv_right hm (by
        unfold QRat.eqv QRat.ofNat
        have hp4 : 2 * P ^ 4 = (P * P) * (2 * P * P) := by simp [Nat.pow_succ]; grind
        rw [hp4]
        change (((P * P : Nat) : Int) * ((2 * P * P : Nat) : Int)) * 1 =
          (((P * P) * (2 * P * P) : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind))
    have hsum := rSum_le_of_le_const (List.range P) hinner
    rw [List.length_range] at hsum
    exact QRat.le_of_eqv_left hflat (QRat.le_of_eqv_right hsum (by
      unfold QRat.eqv QRat.ofNat
      have hp5 : 2 * P ^ 5 = P * (2 * P ^ 4) := by simp [Nat.pow_succ]; grind
      rw [hp5]
      change ((P : Int) * ((2 * P ^ 4 : Nat) : Int)) * 1 = ((P * (2 * P ^ 4) : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind))
  -- Apply Cauchy–Schwarz #2 (`rSum_cauchy_schwarz_gen`) on `pairs`!
  have hCS2 := rSum_cauchy_schwarz_gen pairs (fun p => QRat.ofNat (N_cnt p)) (fun p => v p.1 p.2)
  have hM2_le : M_pair * M_pair ≤ QRat.ofNat (modEnergy P H φ) * QRat.ofNat (2 * P ^ 5) := by
    have h1 := QRat.le_of_eqv_left (QRat.eqv_mul_congr hM_group hM_group) hCS2
    have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (modEnergy P H φ)) hv2_pairs_ub
    have h3 : rSum pairs (fun p => QRat.ofNat (N_cnt p) * QRat.ofNat (N_cnt p)) *
        rSum pairs (fun p => v p.1 p.2 * v p.1 p.2) ≤
        QRat.ofNat (modEnergy P H φ) * rSum pairs (fun p => v p.1 p.2 * v p.1 p.2) :=
      QRat.le_of_eqv_left (QRat.eqv_mul_congr hN2_eq_energy (QRat.eqv_refl _)) (QRat.le_refl _)
    exact QRat.le_trans h1 (QRat.le_trans h3 h2)
  have hM2_lb := qrat_sq_le_sq (qrat_ofNat_nonneg (P ^ 4)) hM_lb
  have hP3_le_energy : P ^ 3 ≤ (524288 * K_u3 ^ 4) * modEnergy P H φ := by
    have hcomb := QRat.le_trans hM2_lb
      (QRat.le_of_eqv_left (by
        unfold QRat.eqv QRat.ofNat; let K := 512 * K_u3 * K_u3
        change (((K : Int) * M_pair.num) * ((K : Int) * M_pair.num)) * ((1 * (M_pair.den * M_pair.den) : Nat) : Int) =
          (((K * K : Nat) : Int) * (M_pair.num * M_pair.num)) * (((1 * M_pair.den) * (1 * M_pair.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg ((512 * K_u3 * K_u3) * (512 * K_u3 * K_u3))) hM2_le))
    change (((P ^ 4 : Nat) : Int) * ((P ^ 4 : Nat) : Int)) * ((1 * (1 * 1) : Nat) : Int) ≤
      ((((512 * K_u3 * K_u3) * (512 * K_u3 * K_u3) : Nat) : Int) * ((modEnergy P H φ : Int) * ((2 * P ^ 5 : Nat) : Int))) * ((1 * 1 : Nat) : Int) at hcomb
    simp only [Int.natCast_mul, Int.natCast_one] at hcomb
    have hp8 : P ^ 4 * P ^ 4 = P ^ 3 * P ^ 5 := by rw [← Nat.pow_add, ← Nat.pow_add]
    have hconst : (512 * K_u3 * K_u3) * (512 * K_u3 * K_u3) * 2 = 524288 * K_u3 ^ 4 := by
      have hk4 : K_u3 ^ 4 = K_u3 * K_u3 * K_u3 * K_u3 := by simp [Nat.pow_succ]
      rw [hk4]; grind
    have hP5_pos : (0 : Int) < ((P ^ 5 : Nat) : Int) := by
      have : 0 < P ^ 5 := Nat.pow_pos hPpos; omega
    have h1 : ((P ^ 3 * P ^ 5 : Nat) : Int) ≤ ((524288 * K_u3 ^ 4 * modEnergy P H φ * P ^ 5 : Nat) : Int) := by
      rw [← hp8]; simp only [Int.natCast_mul]
      have hci : (((512 * K_u3 * K_u3) * (512 * K_u3 * K_u3) * 2 : Nat) : Int) = ((524288 * K_u3 ^ 4 : Nat) : Int) := by rw [hconst]
      simp only [Int.natCast_mul] at hci; grind
    simp only [Int.natCast_mul] at h1
    have h2 := Int.le_of_mul_le_mul_right (by grind : ((P ^ 3 : Nat) : Int) * ((P ^ 5 : Nat) : Int) ≤
      (((524288 * K_u3 ^ 4 : Nat) : Int) * (modEnergy P H φ : Int)) * ((P ^ 5 : Nat) : Int)) hP5_pos
    have h3 : ((P ^ 3 : Nat) : Int) ≤ (((524288 * K_u3 ^ 4) * modEnergy P H φ : Nat) : Int) := by
      simp only [Int.natCast_mul]; exact h2
    exact Int.ofNat_le.mp h3
  have hH3_le_P3 : H.card ^ 3 ≤ P ^ 3 := by
    have hle : H.card ≤ P := by
      change Hlist.length ≤ P; calc Hlist.length ≤ (List.range P).length := List.length_filter_le _ _
        _ = P := List.length_range
    exact Nat.pow_le_pow_left hle 3
  exact ⟨H, φ, hH_pos, hH_lt, fun h _ => hφ_lt h, hH_card_lb, Nat.le_trans hH3_le_P3 hP3_le_energy, hH_heavy⟩

/-! ### Section 6: Algebraic Decoupling & Local Quadratic Correlation (`u3_to_local_quad_corr`) -/

/-- Exact energy constant `K_E = 524288 * K_u3^4` exported from `u3_to_phase_graph`. -/
abbrev gowersKE (K_u3 : Nat) : Nat := 524288 * K_u3 ^ 4

/-- Exact BSG + Plünnecke–Ruzsa + Ruzsa-modeling density parameter `G(K_u3)`. -/
abbrev gowersG (K_u3 : Nat) : Nat := 4864 * (2 ^ 42 * (gowersKE K_u3) ^ 10) ^ 12

/-- Exact Parseval cross-correlation bound: for `u, v : Nat → GaussRat` with `|u t|² ≤ 1`, `|v y|² ≤ 1`,
    `∑_y |v y|² ≤ S₂`, and `P * ∑_s |∑_t u(t) v((t+s)%P)|² ≤ (max_r |dft u r|²) * (P * S₂ + err)`:
    `∑_{s < P} |∑_{t < P} u t * v ((t + s) % P)|² ≤ 2 * S₂ * (max_{r < P} |dft u r|²) + 64 * P^7 * 5^P / E`! -/
private theorem cross_corr_parseval_bound {P E S₂ : Nat} (hP : 3 ≤ P) (hE : 1 ≤ E)
    (R : RatRootOfUnity P E) (u v : Nat → GaussRat)
    (hu : ∀ t, t < P → (u t).normSq ≤ QRat.one)
    (hv : ∀ y, y < P → (v y).normSq ≤ QRat.one)
    (hv_l2 : rSum (List.range P) (fun y => (v y).normSq) ≤ QRat.ofNat S₂)
    (hS₂_pos : 1 ≤ S₂) (hE_big : 16 * P ^ 5 * 5 ^ P ≤ E * P) :
    let corr : Nat → GaussRat := fun s => gSum (List.range P) (fun t => u t * v ((t + s) % P))
    let rMax := qArgmax (List.range P) (fun r => (dft R.ω P u r).normSq)
    QRat.ofNat E * (rSum (List.range P) (fun s => (corr s).normSq) -
        QRat.ofNat (2 * S₂) * (dft R.ω P u rMax).normSq) ≤
      QRat.ofNat (32 * P ^ 6 * 5 ^ P) := by
  dsimp only
  have hPpos : 0 < P := by omega
  let corr : Nat → GaussRat := fun s => gSum (List.range P) (fun t => u t * v ((t + s) % P))
  let rMax := qArgmax (List.range P) (fun r => (dft R.ω P u r).normSq)
  have hrMax_ge : ∀ r < P, (dft R.ω P u r).normSq ≤ (dft R.ω P u rMax).normSq :=
    fun r hr => qArgmax_ge (fun r => (dft R.ω P u r).normSq) r (List.mem_range.mpr hr)
  -- 1. `|(corr s)|² ≤ P²`, so `dft_parseval_approx` gives `E * (P * ∑ |corr|² - ∑ |dft corr|²) ≤ 16 P^7 5^P`.
  have hcorr_bd : ∀ s, s < P → (corr s).normSq ≤ QRat.ofNat (P * P) := by
    intro s _
    have hcs := normSq_gSum_le_rSum (List.range P) (fun t => u t * v ((t + s) % P))
    rw [List.length_range] at hcs
    have ht : ∀ t ∈ List.range P, (u t * v ((t + s) % P)).normSq ≤ QRat.one := by
      intro t ht
      have hm := normSq_mul (u t) (v ((t + s) % P))
      have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (u t)) (hv ((t + s) % P) (Nat.mod_lt _ hPpos))
      have h2 := QRat.mul_le_mul_of_nonneg_right (hu t (List.mem_range.mp ht)) (by decide : QRat.zero ≤ QRat.one)
      exact QRat.le_of_eqv_left hm (QRat.le_trans h1 (QRat.le_of_eqv_right h2 (by decide)))
    have hsum := rSum_le_of_le_const (List.range P) ht
    rw [List.length_range] at hsum
    exact QRat.le_of_eqv_right (QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)) (by
      unfold QRat.eqv QRat.ofNat QRat.one
      change ((P : Int) * ((P : Int) * 1)) * 1 = ((P * P : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind)
  have hpars_c := (dft_parseval_approx hP hE R corr (qrat_ofNat_nonneg (P * P)) hcorr_bd).2
  -- 2. For every `r < P`, compare `dft corr r` with `dft u (negMod P r) * dft v r`!
  have hdft_fact : ∀ r < P,
      QRat.ofNat E * ((dft R.ω P corr r).normSq -
        (dft R.ω P u (negMod P r)).normSq * (dft R.ω P v r).normSq) ≤ QRat.ofNat (8 * P ^ 4) := by
    intro r _
    let A := dft R.ω P corr r
    let B := dft R.ω P u (negMod P r) * dft R.ω P v r
    have hB_norm : B.normSq ≈q (dft R.ω P u (negMod P r)).normSq * (dft R.ω P v r).normSq := normSq_mul _ _
    -- Expand `A` as `∑_{t, y < P} u t * v y * χ(r * subMod P y t)` and `B` as `∑_{t, y < P} u t * v y * (χ(negMod P r * t) * χ(r * y))`!
    have hgswap : ∀ (la lb : List Nat) (F : Nat → Nat → GaussRat),
        gSum la (fun a => gSum lb (fun b => F a b)) ≈g gSum lb (fun b => gSum la (fun a => F a b)) := by
      intro la; induction la with
      | nil =>
        intro lb F; simp only [gSum]; induction lb with
        | nil => exact GaussRat.eqv_refl _
        | cons b bs ihb => simp only [gSum]; exact GaussRat.eqv_trans ihb (GaussRat.eqv_symm (GaussRat.zero_add_eqv _))
      | cons a as iha =>
        intro lb F; simp only [gSum]
        exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (iha lb F))
          (GaussRat.eqv_symm (gSum_add lb (fun b => F a b) (fun b => gSum as (fun a' => F a' b))))
    have hA_exp : A ≈g gSum (List.range P) (fun t => gSum (List.range P) (fun y =>
        (u t * v y) * χ R.ω P (r * subMod P y t))) := by
      have s1 := gSum_eqv_congr (List.range P) fun s _ =>
        GaussRat.eqv_symm (gSum_mul_right (List.range P) (fun t => u t * v ((t + s) % P)) (χ R.ω P (r * s)))
      have s2 := hgswap (List.range P) (List.range P) (fun s t => (u t * v ((t + s) % P)) * χ R.ω P (r * s))
      have s3 : gSum (List.range P) (fun t => gSum (List.range P) (fun s => (u t * v ((t + s) % P)) * χ R.ω P (r * s))) ≈g
          gSum (List.range P) (fun t => gSum (List.range P) (fun y => (u t * v y) * χ R.ω P (r * subMod P y t))) := by
        apply gSum_eqv_congr (List.range P); intro t _
        have hsh := gSum_shift_range hPpos t (fun y => (u t * v y) * χ R.ω P (r * subMod P y t))
        refine GaussRat.eqv_trans (gSum_eqv_congr (List.range P) fun s hs => ?_) hsh
        have hcan : subMod P ((s + t) % P) t = s := subMod_addMod_cancel hPpos (List.mem_range.mp hs) t
        have hcomm : (t + s) % P = (s + t) % P := by rw [Nat.add_comm]
        rw [hcomm, hcan]; exact GaussRat.eqv_refl _
      exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
    have hB_exp : B ≈g gSum (List.range P) (fun t => gSum (List.range P) (fun y =>
        (u t * v y) * (χ R.ω P (negMod P r * t) * χ R.ω P (r * y)))) := by
      have s1 := GaussRat.eqv_symm (gSum_mul_right (List.range P)
        (fun t => u t * χ R.ω P (negMod P r * t)) (gSum (List.range P) (fun y => v y * χ R.ω P (r * y))))
      have s2 := gSum_eqv_congr (List.range P) fun t _ =>
        GaussRat.eqv_symm (gSum_mul_left (List.range P) (u t * χ R.ω P (negMod P r * t)) (fun y => v y * χ R.ω P (r * y)))
      have s3 : gSum (List.range P) (fun t => gSum (List.range P) (fun y =>
            (u t * χ R.ω P (negMod P r * t)) * (v y * χ R.ω P (r * y)))) ≈g
          gSum (List.range P) (fun t => gSum (List.range P) (fun y =>
            (u t * v y) * (χ R.ω P (negMod P r * t) * χ R.ω P (r * y)))) := by
        apply gSum_eqv_congr (List.range P); intro t _
        apply gSum_eqv_congr (List.range P); intro y _
        have a1 := GaussRat.mul_assoc_eqv (u t) (χ R.ω P (negMod P r * t)) (v y * χ R.ω P (r * y))
        have a2 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (u t))
          (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv (χ R.ω P (negMod P r * t)) (v y) (χ R.ω P (r * y))))
        have a3 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (u t))
          (GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv (χ R.ω P (negMod P r * t)) (v y)) (GaussRat.eqv_refl (χ R.ω P (r * y))))
        have a4 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (u t)) (GaussRat.mul_assoc_eqv (v y) (χ R.ω P (negMod P r * t)) (χ R.ω P (r * y)))
        have a5 := GaussRat.eqv_symm (GaussRat.mul_assoc_eqv (u t) (v y) (χ R.ω P (negMod P r * t) * χ R.ω P (r * y)))
        exact GaussRat.eqv_trans a1 (GaussRat.eqv_trans a2 (GaussRat.eqv_trans a3 (GaussRat.eqv_trans a4 a5)))
      exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
    have hAB_diff : QRat.ofNat (E * E) * (A - B).normSq ≤ QRat.ofNat (P ^ 4) := by
      have hsub : A - B ≈g gSum (List.range P) (fun t => gSum (List.range P) (fun y =>
          (u t * v y) * (χ R.ω P (r * subMod P y t) - χ R.ω P (negMod P r * t) * χ R.ω P (r * y)))) := by
        have s1 := GaussRat.eqv_sub_congr hA_exp hB_exp
        have s2 := GaussRat.eqv_symm (gSum_sub (List.range P)
          (fun t => gSum (List.range P) (fun y => (u t * v y) * χ R.ω P (r * subMod P y t)))
          (fun t => gSum (List.range P) (fun y => (u t * v y) * (χ R.ω P (negMod P r * t) * χ R.ω P (r * y)))))
        have s3 := gSum_eqv_congr (List.range P) fun t _ =>
          GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_sub (List.range P)
            (fun y => (u t * v y) * χ R.ω P (r * subMod P y t))
            (fun y => (u t * v y) * (χ R.ω P (negMod P r * t) * χ R.ω P (r * y)))))
            (gSum_eqv_congr (List.range P) fun y _ => GaussRat.eqv_symm (GaussRat.mul_sub_eqv _ _ _))
        exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
      have hcs1 := normSq_gSum_le_rSum (List.range P) (fun t => gSum (List.range P) (fun y =>
          (u t * v y) * (χ R.ω P (r * subMod P y t) - χ R.ω P (negMod P r * t) * χ R.ω P (r * y))))
      rw [List.length_range] at hcs1
      have hterm : ∀ t ∈ List.range P,
          (gSum (List.range P) (fun y => (u t * v y) *
            (χ R.ω P (r * subMod P y t) - χ R.ω P (negMod P r * t) * χ R.ω P (r * y)))).normSq ≤
          QRat.ofNat (P * P) * (R.ω.pow P - GaussRat.one).normSq := by
        intro t ht
        have hcs2 := normSq_gSum_le_rSum (List.range P) (fun y => (u t * v y) *
          (χ R.ω P (r * subMod P y t) - χ R.ω P (negMod P r * t) * χ R.ω P (r * y)))
        rw [List.length_range] at hcs2
        have hy : ∀ y ∈ List.range P, ((u t * v y) *
            (χ R.ω P (r * subMod P y t) - χ R.ω P (negMod P r * t) * χ R.ω P (r * y))).normSq ≤
            (R.ω.pow P - GaussRat.one).normSq := by
          intro y hy
          have hmod_eq : (r * subMod P y t) % P = (negMod P r * t + r * y) % P := by
            rw [mul_subMod_mod hPpos r y t, subMod_eq_addMod_negMod, addMod_comm]
            unfold addMod
            have hneg : (negMod P r * t) % P = negMod P (r * t) := by
              rw [Nat.mul_comm, mul_negMod_mod hPpos t r, Nat.mul_comm]
            rw [← hneg, Nat.mod_add_mod]
          have hχ_eq : χ R.ω P (r * subMod P y t) = χ R.ω P (negMod P r * t + r * y) := by unfold χ; rw [hmod_eq]
          rw [hχ_eq]
          have hm := normSq_mul (u t * v y) (χ R.ω P (negMod P r * t + r * y) - χ R.ω P (negMod P r * t) * χ R.ω P (r * y))
          have huv : (u t * v y).normSq ≤ QRat.one := by
            have m := normSq_mul (u t) (v y)
            have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (u t)) (hv y (List.mem_range.mp hy))
            have h2 := QRat.mul_le_mul_of_nonneg_right (hu t (List.mem_range.mp ht)) (by decide : QRat.zero ≤ QRat.one)
            exact QRat.le_of_eqv_left m (QRat.le_trans h1 (QRat.le_of_eqv_right h2 (by decide : QRat.one * QRat.one ≈q QRat.one)))
          have h1 := QRat.mul_le_mul_of_nonneg_right huv
            (GaussRat.normSq_nonneg (χ R.ω P (negMod P r * t + r * y) - χ R.ω P (negMod P r * t) * χ R.ω P (r * y)))
          exact QRat.le_trans (QRat.le_of_eqv_left hm (QRat.le_of_eqv_right h1 (QRat.one_mul_eqv _)))
            (χ_add_approx R.unit P hPpos (negMod P r * t) (r * y))
        have hsum := rSum_le_of_le_const (List.range P) hy
        rw [List.length_range] at hsum
        have hcomb := QRat.le_trans hcs2 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
        exact QRat.le_of_eqv_right hcomb (by
          unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
          change ((P : Int) * ((P : Int) * W.num)) * ((1 * W.den : Nat) : Int) =
            (((P * P : Nat) : Int) * W.num) * ((1 * (1 * W.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind)
      have hsum := rSum_le_of_le_const (List.range P) hterm
      rw [List.length_range] at hsum
      have hbd := QRat.le_trans (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsub) hcs1)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
      have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hbd
      have hre : QRat.ofNat (E * E) * (QRat.ofNat P * (QRat.ofNat P * (QRat.ofNat (P * P) * (R.ω.pow P - GaussRat.one).normSq))) ≈q
          QRat.ofNat (P ^ 4) * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
        have hp4 : P ^ 4 = P * P * (P * P) := by simp [Nat.pow_succ]; grind
        rw [hp4]; unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
        change (((E * E : Nat) : Int) * ((P : Int) * ((P : Int) * (((P * P : Nat) : Int) * W.num)))) * ((1 * (1 * W.den) : Nat) : Int) =
          (((P * P * (P * P) : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * (1 * (1 * W.den))) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_trans (QRat.le_of_eqv_right hmul hre)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P ^ 4)) R.pow_P_close) (QRat.mul_one_eqv _))
    have hA_le : A.normSq ≤ QRat.ofNat (P ^ 4) := by
      have hcs := normSq_gSum_le_rSum (List.range P) (fun s => corr s * χ R.ω P (r * s))
      rw [List.length_range] at hcs
      have ht : ∀ s ∈ List.range P, (corr s * χ R.ω P (r * s)).normSq ≤ QRat.ofNat (P * P) := fun s hs => by
        have hm := normSq_mul (corr s) (χ R.ω P (r * s))
        have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P (r * s))) (QRat.mul_one_eqv _))
        exact QRat.le_of_eqv_left h1 (hcorr_bd s (List.mem_range.mp hs))
      have hsum := rSum_le_of_le_const (List.range P) ht
      rw [List.length_range] at hsum
      have hp4 : P ^ 4 = P * (P * (P * P)) := by simp [Nat.pow_succ]; grind
      rw [hp4]
      exact QRat.le_of_eqv_right (QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)) (by
        unfold QRat.eqv QRat.ofNat
        change ((P : Int) * ((P : Int) * ((P * P : Nat) : Int))) * 1 = ((P * (P * (P * P)) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind)
    have hdft_le : ∀ w : Nat → GaussRat, (∀ x, x < P → (w x).normSq ≤ QRat.one) → ∀ q : Nat, (dft R.ω P w q).normSq ≤ QRat.ofNat (P * P) := by
      intro w hw q
      have hcs := normSq_gSum_le_rSum (List.range P) (fun x => w x * χ R.ω P (q * x))
      rw [List.length_range] at hcs
      have ht : ∀ x ∈ List.range P, (w x * χ R.ω P (q * x)).normSq ≤ QRat.one := fun x hx => by
        have hm := normSq_mul (w x) (χ R.ω P (q * x))
        have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P (q * x))) (QRat.mul_one_eqv _))
        exact QRat.le_of_eqv_left h1 (hw x (List.mem_range.mp hx))
      have hsum := rSum_le_of_le_const (List.range P) ht
      rw [List.length_range] at hsum
      exact QRat.le_of_eqv_right (QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)) (by
        unfold QRat.eqv QRat.ofNat QRat.one
        change ((P : Int) * ((P : Int) * 1)) * 1 = ((P * P : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind)
    have hB_le : B.normSq ≤ QRat.ofNat (P ^ 4) := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (dft R.ω P u (negMod P r))) (hdft_le v hv r)
      have h2 := QRat.mul_le_mul_of_nonneg_right (hdft_le u hu (negMod P r)) (qrat_ofNat_nonneg (P * P))
      have hp4 : P ^ 4 = (P * P) * (P * P) := by simp [Nat.pow_succ]; grind
      rw [hp4]
      exact QRat.le_of_eqv_left hB_norm (QRat.le_trans h1 (QRat.le_of_eqv_right h2 (by
        unfold QRat.eqv QRat.ofNat
        change (((P * P : Nat) : Int) * ((P * P : Nat) : Int)) * 1 = (((P * P) * (P * P) : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind)))
    have hpos_or : QRat.ofNat E * (A.normSq - B.normSq) ≤ QRat.ofNat (8 * P ^ 4) :=
      normSq_sub_le_of_diff_bound hA_le hB_le hAB_diff (by grind)
    exact QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) (QRat.eqv_sub_congr (QRat.eqv_refl A.normSq) (QRat.eqv_symm hB_norm))) hpos_or
  -- 3. Apply `dft_parseval_approx` to `v`: `∑_r |dft v r|² ≤ P * S₂ + 16 P^5 5^P / E ≤ 2 * P * S₂`!
  have hpars_v_ub : rSum (List.range P) (fun r => (dft R.ω P v r).normSq) ≤ QRat.ofNat (2 * P * S₂) := by
    have hp := (dft_parseval_approx hP hE R v (by decide) hv).1
    let L := rSum (List.range P) (fun r => (dft R.ω P v r).normSq)
    let M := QRat.ofNat P * rSum (List.range P) (fun y => (v y).normSq)
    have hM_le : M ≤ QRat.ofNat (P * S₂) :=
      QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hv_l2) (by
        unfold QRat.eqv QRat.ofNat
        change ((P : Int) * (S₂ : Int)) * 1 = ((P * S₂ : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind)
    have herr_le : 16 * P * P * P * P * P * 5 ^ P ≤ E * (P * S₂) := by
      have hp5 : 16 * P * P * P * P * P * 5 ^ P = 16 * P ^ 5 * 5 ^ P := by
        have h : P * P * P * P * P = P ^ 5 := by simp [Nat.pow_succ]
        rw [← h]; grind
      rw [hp5]
      have h1 : E * P ≤ E * (P * S₂) := by
        have := Nat.mul_le_mul_left (E * P) hS₂_pos; grind
      omega
    change ((E : Int) * (L.num * (M.den : Int) - M.num * (L.den : Int))) * ((1 * 1 : Nat) : Int) ≤
      (((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) * 1) * ((1 * (L.den * M.den) : Nat) : Int) at hp
    change M.num * 1 ≤ ((P * S₂ : Nat) : Int) * (M.den : Int) at hM_le
    change L.num * 1 ≤ ((2 * P * S₂ : Nat) : Int) * (L.den : Int)
    have hLd := QRat.den_int_pos L; have hMd := QRat.den_int_pos M
    have hEint : (0 : Int) < (E : Int) := by omega
    have herr_i : ((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) ≤ (E : Int) * ((P * S₂ : Nat) : Int) := by
      have := Int.ofNat_le.mpr herr_le; simp only [Int.natCast_mul] at this ⊢; exact this
    simp only [Int.natCast_mul, Int.natCast_one] at hp hM_le herr_i ⊢
    have h1 := Int.mul_le_mul_of_nonneg_right herr_i (Int.mul_nonneg (Int.le_of_lt hLd) (Int.le_of_lt hMd))
    have h2 : (E : Int) * (L.num * (M.den : Int) - M.num * (L.den : Int)) ≤ (E : Int) * (((P : Int) * (S₂ : Int)) * ((L.den : Int) * (M.den : Int))) := by grind
    have h3 := Int.le_of_mul_le_mul_left h2 hEint
    have h4 := Int.mul_le_mul_of_nonneg_right hM_le (Int.le_of_lt hLd)
    have h5 : L.num * (M.den : Int) ≤ (2 * (P : Int) * (S₂ : Int) * (L.den : Int)) * (M.den : Int) := by grind
    have h6 := Int.le_of_mul_le_mul_right h5 hMd
    grind
  -- 4. Combine `hpars_c` + `∑_{r < P} hdft_fact r` + `hpars_v_ub`, then cancel `P`!
  have hsum_f := rSum_le_of_le_const (List.range P) (fun r hr => hdft_fact r (List.mem_range.mp hr))
  rw [List.length_range] at hsum_f
  have hpull_f : rSum (List.range P) (fun r => QRat.ofNat E * ((dft R.ω P corr r).normSq -
        (dft R.ω P u (negMod P r)).normSq * (dft R.ω P v r).normSq)) ≈q
      QRat.ofNat E * (rSum (List.range P) (fun r => (dft R.ω P corr r).normSq) -
        rSum (List.range P) (fun r => (dft R.ω P u (negMod P r)).normSq * (dft R.ω P v r).normSq)) :=
    QRat.eqv_trans (rSum_mul_left (List.range P) (QRat.ofNat E) _)
      (QRat.eqv_mul_congr (QRat.eqv_refl _) (rSum_sub (List.range P) _ _))
  have hmax_bd : rSum (List.range P) (fun r => (dft R.ω P u (negMod P r)).normSq * (dft R.ω P v r).normSq) ≤
      QRat.ofNat (2 * P * S₂) * (dft R.ω P u rMax).normSq := by
    have ht : ∀ r ∈ List.range P, (dft R.ω P u (negMod P r)).normSq * (dft R.ω P v r).normSq ≤
        (dft R.ω P u rMax).normSq * (dft R.ω P v r).normSq := fun r _ =>
      QRat.mul_le_mul_of_nonneg_right (hrMax_ge (negMod P r) (negMod_lt hPpos r)) (GaussRat.normSq_nonneg _)
    have hs := QRat.le_of_eqv_right (rSum_le_rSum (List.range P) ht) (rSum_mul_left (List.range P) (dft R.ω P u rMax).normSq _)
    exact QRat.le_trans hs (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hpars_v_ub) (QRat.mul_comm_eqv _ _))
  -- Add `hpars_c` + `hsum_f`:
  have hadd := QRat.add_le_add hpars_c (QRat.le_of_eqv_left (QRat.eqv_symm hpull_f) hsum_f)
  let C := rSum (List.range P) (fun s => (corr s).normSq)
  let D := rSum (List.range P) (fun r => (dft R.ω P corr r).normSq)
  let B := rSum (List.range P) (fun r => (dft R.ω P u (negMod P r)).normSq * (dft R.ω P v r).normSq)
  let U := (dft R.ω P u rMax).normSq
  have htel : QRat.ofNat E * (QRat.ofNat P * C - D) + QRat.ofNat E * (D - B) ≈q QRat.ofNat E * (QRat.ofNat P * C - B) := by
    have h1 := QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat E) (QRat.ofNat P * C - D) (D - B))
    have hcan : (QRat.ofNat P * C - D) + (D - B) ≈q QRat.ofNat P * C - B := by
      let a := QRat.ofNat P * C; unfold QRat.eqv
      change ((a.num * (D.den : Int) - D.num * (a.den : Int)) * ((D.den * B.den : Nat) : Int) +
          (D.num * (B.den : Int) - B.num * (D.den : Int)) * ((a.den * D.den : Nat) : Int)) * ((a.den * B.den : Nat) : Int) =
        (a.num * (B.den : Int) - B.num * (a.den : Int)) * (((a.den * D.den) * (D.den * B.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) hcan)
  have hcomb := QRat.le_of_eqv_left (QRat.eqv_symm htel) hadd
  have hrhs_le : QRat.ofNat (16 * P * P * P * P * P * 5 ^ P) * QRat.ofNat (P * P) + QRat.ofNat P * QRat.ofNat (8 * P ^ 4) ≤
      QRat.ofNat (32 * P ^ 7 * 5 ^ P) := by
    unfold QRat.ofNat
    change ((((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) * ((P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int) +
        ((P : Int) * ((8 * P ^ 4 : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1 ≤
      ((32 * P ^ 7 * 5 ^ P : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hp7 : P * P * P * P * P * (P * P) = P ^ 7 := by simp [Nat.pow_succ]; grind
    have hle5 : 8 * (P * P ^ 4) ≤ 16 * P ^ 7 * 5 ^ P := by
      have h5 : 1 ≤ 5 ^ P := Nat.one_le_pow P 5 (by omega)
      have hp57 : P * P ^ 4 ≤ P ^ 7 := by
        have h1 : P * P ^ 4 = P ^ 5 := by rw [Nat.mul_comm]; rfl
        rw [h1]; exact Nat.pow_le_pow_right hPpos (by omega)
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 8 ≤ 16) hp57) h5; grind
    have h1 : (16 : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) * ((5 ^ P : Nat) : Int) * ((P : Int) * (P : Int)) =
        (16 : Int) * ((P ^ 7 : Nat) : Int) * ((5 ^ P : Nat) : Int) := by
      have hp7i : ((P ^ 7 : Nat) : Int) = (P : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) * ((P : Int) * (P : Int)) := by
        rw [← hp7]; simp only [Int.natCast_mul]
      rw [hp7i]; grind
    have h2 : (P : Int) * ((8 : Int) * ((P ^ 4 : Nat) : Int)) ≤ (16 : Int) * ((P ^ 7 : Nat) : Int) * ((5 ^ P : Nat) : Int) := by
      have := Int.ofNat_le.mpr hle5; simp only [Int.natCast_mul] at this; grind
    grind
  have hfin := QRat.le_trans hcomb hrhs_le
  -- Replace `B` by `2 * P * S₂ * U` and divide out `P`!
  change ((E : Int) * (((P : Int) * C.num) * (B.den : Int) - B.num * ((1 * C.den : Nat) : Int))) * 1 ≤
    ((32 * P ^ 7 * 5 ^ P : Nat) : Int) * ((1 * ((1 * C.den) * B.den) : Nat) : Int) at hfin
  change B.num * ((1 * U.den : Nat) : Int) ≤ (((2 * P * S₂ : Nat) : Int) * U.num) * (B.den : Int) at hmax_bd
  change ((E : Int) * (C.num * ((1 * U.den : Nat) : Int) - (((2 * S₂ : Nat) : Int) * U.num) * (C.den : Int))) * 1 ≤
    ((32 * P ^ 6 * 5 ^ P : Nat) : Int) * ((1 * (C.den * (1 * U.den)) : Nat) : Int)
  have hCd := QRat.den_int_pos C; have hBd := QRat.den_int_pos B; have hUd := QRat.den_int_pos U
  have hPint : (0 : Int) < (P : Int) := by omega
  have hp7 : 32 * P ^ 7 * 5 ^ P = P * (32 * P ^ 6 * 5 ^ P) := by
    have : P ^ 7 = P * P ^ 6 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [this]; grind
  rw [hp7] at hfin
  simp only [Int.natCast_mul, Int.natCast_one] at hfin hmax_bd ⊢
  have hm1 := Int.mul_le_mul_of_nonneg_right hfin (Int.le_of_lt hUd)
  have hm2 := Int.mul_le_mul_of_nonneg_left hmax_bd (Int.mul_nonneg (by omega : (0 : Int) ≤ (E : Int)) (Int.le_of_lt hCd))
  have hstep : (P : Int) * ((E : Int) * (C.num * (U.den : Int) - (2 * (S₂ : Int) * U.num) * (C.den : Int))) * (B.den : Int) ≤
      (P : Int) * (((32 * P ^ 6 * 5 ^ P : Nat) : Int) * ((C.den : Int) * (U.den : Int))) * (B.den : Int) := by grind
  have hstep2 := Int.le_of_mul_le_mul_right hstep hBd
  have hres := Int.le_of_mul_le_mul_left hstep2 hPint
  simp only [Int.natCast_mul] at hres; grind

/-- **Gowers (1998) `U³` Inverse → Local Quadratic Correlation Theorem (`u3_to_local_quad_corr`):**
    Combines `u3_to_phase_graph`, `phase_graph_to_linear_piece` (`BSGAndRuzsaModel`), exact
    algebraic decoupling `2 t s = (t + s)² - t² - s²`, and `cross_corr_parseval_bound`!
    Produces `1 ≤ w₁ < P`, `c_neg < P`, and `β : Nat → Nat` (`β j < P`) such that for
    `g(t) := f((t * w₁) % P)` and `M := P / L`:
    `L * P ≤ (512 * K_u3 * gowersG K_u3) * ∑_{j < M} |∑_{u < L} g(jL+u) χ(c_neg (jL+u)² + β j (jL+u))|²`! -/
theorem u3_to_local_quad_corr {P K_u3 L E : Nat}
    (hP_prime : IsPrimeNat P) (hP128 : 128 ≤ P) (hK_u3 : 1 ≤ K_u3)
    (f : Nat → QRat) (hf_bd : ∀ x, x < P → qAbs (f x) ≤ QRat.one)
    (hU3 : QRat.ofNat (P * P * P * P) ≤ QRat.ofNat K_u3 * U3Raw P f)
    (hL_pos : 1 ≤ L)
    (hL_lb : 2 * gowersG K_u3 ≤ L + 1)
    (hL_ub1 : 32 * gowersKE K_u3 * (64 * L) ^ (16 * gowersG K_u3 * gowersG K_u3) * (8 * K_u3) < 24 * P)
    (hL_ub2 : 64 * K_u3 * gowersG K_u3 * L ≤ P)
    (hE : 2 ^ 20 * P ^ 9 * 5 ^ P * K_u3 ^ 4 * gowersG K_u3 ≤ E)
    (R : RatRootOfUnity P E) :
    ∃ (w₁ c_neg : Nat) (β : Nat → Nat),
      1 ≤ w₁ ∧ w₁ < P ∧ c_neg < P ∧ (∀ j, j < P / L → β j < P) ∧
      QRat.ofNat (L * P) ≤ QRat.ofNat (512 * K_u3 * gowersG K_u3) *
        rSum (List.range (P / L)) (fun j =>
          (gSum (List.range L) (fun u =>
            ofReal (fun t => f ((t * w₁) % P)) (j * L + u) *
              χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u)))).normSq) := by
  have hP3 : 3 ≤ P := by omega
  have hPpos : 0 < P := by omega
  let K_E := gowersKE K_u3
  let G := gowersG K_u3
  have hKE_pos : 1 ≤ K_E := Nat.mul_pos (by decide) (Nat.pow_pos hK_u3)
  have hG_pos : 1 ≤ G := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hKE_pos)))
  have hE_u3 : 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 ≤ E := by
    have h1 : 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 ≤ 2 ^ 20 * P ^ 9 * 5 ^ P * K_u3 ^ 4 * G := by
      have ha := Nat.mul_le_mul_right (P ^ 9 * 5 ^ P * K_u3 ^ 4) (by decide : 2 ^ 12 ≤ 2 ^ 20)
      have hb := Nat.le_mul_of_pos_right (2 ^ 20 * P ^ 9 * 5 ^ P * K_u3 ^ 4) hG_pos
      grind
    exact Nat.le_trans h1 hE
  have hE1 : 1 ≤ E := by
    have : 1 ≤ 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hPpos)) (Nat.pow_pos (by decide))) (Nat.pow_pos hK_u3)
    omega
  -- Step 1: Extract heavy phase graph `(H, φ)` via `u3_to_phase_graph`.
  obtain ⟨H, φ, hH_pos, hH_lt, hφ_lt, hH_card, hH_energy, hH_heavy⟩ :=
    u3_to_phase_graph hP128 hK_u3 hE_u3 R f hf_bd hU3
  -- Step 2: Extract 1D linear piece `(h₀, u₀, w₁, w₂, S_lin)` via `phase_graph_to_linear_piece`!
  have hL_ub_H : 32 * K_E * (64 * L) ^ (16 * G * G) < 24 * H.card := by
    have h1 : 24 * P ≤ 24 * (8 * K_u3 * H.card) := Nat.mul_le_mul_left 24 hH_card
    have h2 : 32 * K_E * (64 * L) ^ (16 * G * G) * (8 * K_u3) < 24 * H.card * (8 * K_u3) := by grind
    exact Nat.lt_of_mul_lt_mul_right h2
  obtain ⟨h₀, u₀, w₁, w₂, S_lin, hh₀_lt, hu₀_lt, hw₁_1, hw₁_lt, hw₂_lt, hS_nd, hS_leL, hS_dens, hS_lin⟩ :=
    phase_graph_to_linear_piece hP_prime hP128 hKE_pos H φ hH_pos hH_lt hφ_lt hH_energy hL_pos hL_lb hL_ub_H
  -- Step 3: Algebraic decoupling `2 * c ≡ w₁ * w₂ (mod P)` via `inv2` and `w₁_inv`!
  have hP_odd : P % 2 = 1 := by
    by_cases h0 : P % 2 = 0
    · exfalso
      have hdvd : 2 ∣ P := Nat.dvd_of_mod_eq_zero h0
      have h2_or := hP_prime.2 2 hdvd
      omega
    · omega
  let inv2 : Nat := (P + 1) / 2
  have h2inv2 : (2 * inv2) % P = 1 := by
    have h2 : 2 * inv2 = P + 1 := by dsimp only [inv2]; omega
    rw [h2, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨w₁_inv, _, _, hw₁_inv⟩ := exists_nat_inv_mod_prime hP_prime hw₁_1 hw₁_lt
  let a₀ : Nat := (h₀ * w₁_inv) % P
  let b₀ : Nat := (u₀ * w₁) % P
  let c : Nat := (inv2 * (w₁ * w₂)) % P
  let c_neg : Nat := negMod P c
  let g : Nat → QRat := fun t => f ((t * w₁) % P)
  let g₁ : Nat → GaussRat := fun t => ofReal g t * χ R.ω P (b₀ * t + c_neg * (t * t))
  let g₂ : Nat → GaussRat := fun y => ofReal (fun z => g ((z + a₀) % P)) y * χ R.ω P (c * (y * y))
  have ha₀_mul : (a₀ * w₁) % P = h₀ := by
    dsimp only [a₀]
    calc ((h₀ * w₁_inv) % P * w₁) % P = (h₀ * (w₁ * w₁_inv)) % P := by
          rw [Nat.mod_mul_mod]; congr 1; grind
      _ = (h₀ * ((w₁ * w₁_inv) % P)) % P := (Nat.mul_mod_mod ..).symm
      _ = h₀ := by rw [hw₁_inv, Nat.mul_one, Nat.mod_eq_of_lt hh₀_lt]
  have h2c_mod : (2 * c) % P = (w₁ * w₂) % P := by
    dsimp only [c]
    calc (2 * ((inv2 * (w₁ * w₂)) % P)) % P = ((2 * inv2) * (w₁ * w₂)) % P := by
          rw [Nat.mul_mod_mod]; congr 1; grind
      _ = ((2 * inv2) % P * (w₁ * w₂)) % P := (Nat.mod_mul_mod ..).symm
      _ = (w₁ * w₂) % P := by rw [h2inv2, Nat.one_mul]
  have hc_cancel : (c_neg + c) % P = 0 := by
    dsimp only [c_neg]; rw [Nat.add_comm]; exact addMod_negMod_self hPpos c
  have hg_bd : ∀ t, qAbs (g t) ≤ QRat.one := fun t => hf_bd _ (Nat.mod_lt _ hPpos)
  have hg1_bd : ∀ t, (g₁ t).normSq ≤ QRat.one := fun t => by
    have hm := normSq_mul (ofReal g t) (χ R.ω P (b₀ * t + c_neg * (t * t)))
    have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P _)) (QRat.mul_one_eqv _))
    have hof : (ofReal g t).normSq ≈q g t * g t := by
      unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let a := g t
      change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
        (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hsq : g t * g t ≤ QRat.one := QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv (g t)))
      (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) (hg_bd t)) (by decide : QRat.one * QRat.one ≈q QRat.one))
    exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hof) hsq
  have hg2_bd : ∀ y, (g₂ y).normSq ≤ QRat.one := fun y => by
    have hm := normSq_mul (ofReal (fun z => g ((z + a₀) % P)) y) (χ R.ω P (c * (y * y)))
    have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P _)) (QRat.mul_one_eqv _))
    have hof : (ofReal (fun z => g ((z + a₀) % P)) y).normSq ≈q g ((y + a₀) % P) * g ((y + a₀) % P) := by
      unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let a := g ((y + a₀) % P)
      change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
        (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hsq : g ((y + a₀) % P) * g ((y + a₀) % P) ≤ QRat.one := QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv _))
      (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) (hg_bd _)) (by decide : QRat.one * QRat.one ≈q QRat.one))
    exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hof) hsq
  -- Step 4: For EVERY `s ∈ S_lin`, prove `P² ≤ (16 * K_u3) * |∑_{t < P} g₁ t * g₂ ((t + s) % P)|²`!
  let T_s : Nat → GaussRat := fun s => gSum (List.range P) (fun t => g₁ t * g₂ ((t + s) % P))
  have hTs_lb : ∀ s ∈ S_lin, QRat.ofNat (P * P) ≤ QRat.ofNat (16 * K_u3) * (T_s s).normSq := by
    intro s hs
    have ⟨hh_mem, hφ_eq⟩ := hS_lin s hs
    let h_s := (h₀ + s * w₁) % P
    let u_s := (u₀ + s * w₂) % P
    have hheavy := hH_heavy h_s hh_mem
    rw [hφ_eq] at hheavy
    let U := dft R.ω P (ofReal (diffFunc P h_s f)) u_s
    let V := χ R.ω P (c_neg * (s * s)) * T_s s
    have hV_norm : V.normSq ≈q (T_s s).normSq := by
      have hm := normSq_mul (χ R.ω P (c_neg * (s * s))) (T_s s)
      exact QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (χ_normSq R.unit P _) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
    -- Reindex `U` via `x = (w₁ * t) % P` and compare term-by-term with `V`!
    have hU_re : U ≈g gSum (List.range P) (fun t =>
        ofReal (fun z => g z * g ((z + s + a₀) % P)) t * χ R.ω P (u_s * (t * w₁))) := by
      have hsc := GaussRat.eqv_symm (gSum_scale_range hP_prime hw₁_1 hw₁_lt
        (fun x => ofReal (diffFunc P h_s f) x * χ R.ω P (u_s * x)))
      refine GaussRat.eqv_trans hsc (gSum_eqv_congr (List.range P) fun t _ => ?_)
      have hcomm : (w₁ * t) % P = (t * w₁) % P := by rw [Nat.mul_comm]
      have harg2 : ((t * w₁) % P + h_s) % P = (((t + s + a₀) % P) * w₁) % P := by
        dsimp only [h_s]
        calc ((t * w₁) % P + (h₀ + s * w₁) % P) % P = (t * w₁ + (h₀ + s * w₁)) % P := by
              rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (t * w₁ + s * w₁ + h₀) % P := by congr 1; omega
          _ = (t * w₁ + s * w₁ + (a₀ * w₁) % P) % P := by rw [ha₀_mul]
          _ = ((t + s + a₀) * w₁) % P := by rw [Nat.add_mod_mod]; congr 1; grind
          _ = (((t + s + a₀) % P) * w₁) % P := (Nat.mod_mul_mod ..).symm
      have hχ_eq : χ R.ω P (u_s * ((t * w₁) % P)) = χ R.ω P (u_s * (t * w₁)) := by
        unfold χ; rw [Nat.mul_mod_mod]
      rw [hcomm, hχ_eq]; dsimp only [ofReal, diffFunc, g]; rw [harg2]; exact GaussRat.eqv_refl _
    have hV_re : V ≈g gSum (List.range P) (fun t =>
        ofReal (fun z => g z * g ((z + s + a₀) % P)) t *
          (χ R.ω P (c_neg * (s * s)) * (χ R.ω P (b₀ * t + c_neg * (t * t)) * χ R.ω P (c * (((t + s) % P) * ((t + s) % P)))))) := by
      have s1 := GaussRat.eqv_symm (gSum_mul_left (List.range P) (χ R.ω P (c_neg * (s * s))) (fun t => g₁ t * g₂ ((t + s) % P)))
      refine GaussRat.eqv_trans s1 (gSum_eqv_congr (List.range P) fun t _ => ?_)
      have harg_ts : ((t + s) % P + a₀) % P = (t + s + a₀) % P := add_mod_add_eq P t s a₀
      have hp2_eq : ofReal (fun z => g ((z + a₀) % P)) ((t + s) % P) = ofReal (fun z => g ((z + s + a₀) % P)) t := by
        unfold ofReal; dsimp only; rw [harg_ts]
      dsimp only [g₁, g₂]; rw [hp2_eq]
      let p1 := ofReal g t; let p2 := ofReal (fun z => g ((z + s + a₀) % P)) t
      let x0 := χ R.ω P (c_neg * (s * s)); let x1 := χ R.ω P (b₀ * t + c_neg * (t * t))
      let x2 := χ R.ω P (c * (((t + s) % P) * ((t + s) % P)))
      have hprod : p1 * p2 ≈g ofReal (fun z => g z * g ((z + s + a₀) % P)) t := by
        unfold p1 p2 ofReal; constructor
        · unfold QRat.zero QRat.eqv; let a := g t; let b := g ((t + s + a₀) % P)
          change ((a.num * b.num) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((a.den * b.den : Nat) : Int)) * ((a.den * b.den : Nat) : Int) =
            (a.num * b.num) * (((a.den * b.den) * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        · unfold QRat.zero QRat.eqv; let a := g t; let b := g ((t + s + a₀) % P)
          change ((a.num * 0) * ((1 * b.den : Nat) : Int) + (0 * b.num) * ((a.den * 1 : Nat) : Int)) * 1 =
            0 * (((a.den * 1) * (1 * b.den) : Nat) : Int); grind
      have hrearr : x0 * ((p1 * x1) * (p2 * x2)) ≈g (p1 * p2) * (x0 * (x1 * x2)) := by
        have m1 : (p1 * x1) * (p2 * x2) ≈g (p1 * p2) * (x1 * x2) := by
          have a1 := GaussRat.mul_assoc_eqv p1 x1 (p2 * x2)
          have a2 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl p1) (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv x1 p2 x2))
          have a3 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl p1) (GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv x1 p2) (GaussRat.eqv_refl x2))
          have a4 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl p1) (GaussRat.mul_assoc_eqv p2 x1 x2)
          have a5 := GaussRat.eqv_symm (GaussRat.mul_assoc_eqv p1 p2 (x1 * x2))
          exact GaussRat.eqv_trans a1 (GaussRat.eqv_trans a2 (GaussRat.eqv_trans a3 (GaussRat.eqv_trans a4 a5)))
        have m2 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl x0) m1
        have m3 := GaussRat.eqv_symm (GaussRat.mul_assoc_eqv x0 (p1 * p2) (x1 * x2))
        have m4 := GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv x0 (p1 * p2)) (GaussRat.eqv_refl (x1 * x2))
        have m5 := GaussRat.mul_assoc_eqv (p1 * p2) x0 (x1 * x2)
        exact GaussRat.eqv_trans m2 (GaussRat.eqv_trans m3 (GaussRat.eqv_trans m4 m5))
      exact GaussRat.eqv_trans hrearr (GaussRat.eqv_mul_congr hprod (GaussRat.eqv_refl _))
    -- Bound `(U - V).normSq ≤ 8 * P² / E²`!
    have hUV_diff : QRat.ofNat (E * E) * (U - V).normSq ≤ QRat.ofNat (8 * P * P) := by
      have hsub : U - V ≈g gSum (List.range P) (fun t =>
          ofReal (fun z => g z * g ((z + s + a₀) % P)) t *
            (χ R.ω P (u_s * (t * w₁)) -
             χ R.ω P (c_neg * (s * s)) * (χ R.ω P (b₀ * t + c_neg * (t * t)) * χ R.ω P (c * (((t + s) % P) * ((t + s) % P)))))) := by
        have s1 := GaussRat.eqv_sub_congr hU_re hV_re
        have s2 := GaussRat.eqv_symm (gSum_sub (List.range P)
          (fun t => ofReal (fun z => g z * g ((z + s + a₀) % P)) t * χ R.ω P (u_s * (t * w₁)))
          (fun t => ofReal (fun z => g z * g ((z + s + a₀) % P)) t *
            (χ R.ω P (c_neg * (s * s)) * (χ R.ω P (b₀ * t + c_neg * (t * t)) * χ R.ω P (c * (((t + s) % P) * ((t + s) % P)))))))
        have s3 := gSum_eqv_congr (List.range P) fun t _ => GaussRat.eqv_symm (GaussRat.mul_sub_eqv
          (ofReal (fun z => g z * g ((z + s + a₀) % P)) t)
          (χ R.ω P (u_s * (t * w₁)))
          (χ R.ω P (c_neg * (s * s)) * (χ R.ω P (b₀ * t + c_neg * (t * t)) * χ R.ω P (c * (((t + s) % P) * ((t + s) % P))))))
        exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
      have hcs := normSq_gSum_le_rSum (List.range P) (fun t =>
          ofReal (fun z => g z * g ((z + s + a₀) % P)) t *
            (χ R.ω P (u_s * (t * w₁)) -
             χ R.ω P (c_neg * (s * s)) * (χ R.ω P (b₀ * t + c_neg * (t * t)) * χ R.ω P (c * (((t + s) % P) * ((t + s) % P))))))
      rw [List.length_range] at hcs
      have ht : ∀ t ∈ List.range P,
          (ofReal (fun z => g z * g ((z + s + a₀) % P)) t *
            (χ R.ω P (u_s * (t * w₁)) -
             χ R.ω P (c_neg * (s * s)) * (χ R.ω P (b₀ * t + c_neg * (t * t)) * χ R.ω P (c * (((t + s) % P) * ((t + s) % P)))))).normSq ≤
          QRat.ofNat 8 * (R.ω.pow P - GaussRat.one).normSq := by
        intro t _
        -- Key quadratic decoupling identity mod `P`:
        have hmod_dec : (c_neg * (s * s) + (b₀ * t + c_neg * (t * t) + c * (((t + s) % P) * ((t + s) % P)))) % P =
            (u_s * (t * w₁)) % P := by
          have hts_sq : (c * (((t + s) % P) * ((t + s) % P))) % P = (c * ((t + s) * (t + s))) % P := by
            have hsq_mod : (((t + s) % P) * ((t + s) % P)) % P = ((t + s) * (t + s)) % P := by
              rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
            rw [Nat.mul_mod c, hsq_mod, ← Nat.mul_mod]
          have h1 : (c_neg * (s * s) + (b₀ * t + c_neg * (t * t) + c * (((t + s) % P) * ((t + s) % P)))) % P =
              (b₀ * t + (c_neg + c) * (t * t) + (c_neg + c) * (s * s) + (2 * c) * (t * s)) % P := by
            rw [Nat.add_mod (c_neg * (s * s)), Nat.add_mod (b₀ * t + c_neg * (t * t)), hts_sq,
                ← Nat.add_mod (b₀ * t + c_neg * (t * t)), ← Nat.add_mod (c_neg * (s * s))]
            congr 1; grind
          have h2 : ((c_neg + c) * (t * t)) % P = 0 := by rw [Nat.mul_mod, hc_cancel, Nat.zero_mul, Nat.zero_mod]
          have h3 : ((c_neg + c) * (s * s)) % P = 0 := by rw [Nat.mul_mod, hc_cancel, Nat.zero_mul, Nat.zero_mod]
          have h4 : ((2 * c) * (t * s)) % P = ((w₁ * w₂) * (t * s)) % P := by rw [Nat.mul_mod, h2c_mod, ← Nat.mul_mod]
          have h5 : (b₀ * t) % P = (u₀ * (t * w₁)) % P := by
            dsimp only [b₀]; rw [Nat.mod_mul_mod]; congr 1; grind
          rw [h1]
          calc (b₀ * t + (c_neg + c) * (t * t) + (c_neg + c) * (s * s) + (2 * c) * (t * s)) % P
              = (((b₀ * t + (c_neg + c) * (t * t)) % P + ((c_neg + c) * (s * s)) % P) % P + ((2 * c) * (t * s)) % P) % P := by
                rw [Nat.add_mod (_ + _), Nat.add_mod (_ + _)]
            _ = (((b₀ * t) % P + ((c_neg + c) * (t * t)) % P) % P + ((2 * c) * (t * s)) % P) % P := by
                rw [h3, Nat.add_zero, Nat.mod_mod, Nat.add_mod (b₀ * t)]
            _ = (u₀ * (t * w₁) + (w₁ * w₂) * (t * s)) % P := by
                rw [h2, Nat.add_zero, Nat.mod_mod, h5, h4, ← Nat.add_mod]
            _ = ((u₀ + s * w₂) * (t * w₁)) % P := by congr 1; grind
            _ = (u_s * (t * w₁)) % P := by dsimp only [u_s]; rw [Nat.mod_mul_mod]
        let A0 := c_neg * (s * s); let A1 := b₀ * t + c_neg * (t * t); let A2 := c * (((t + s) % P) * ((t + s) % P))
        have hχ_eq : χ R.ω P (u_s * (t * w₁)) = χ R.ω P (A0 + (A1 + A2)) := by unfold χ; rw [← hmod_dec]
        rw [hχ_eq]
        -- Triangle split: `χ(A0 + (A1+A2)) - χ(A0)*(χ(A1)*χ(A2)) = (χ(A0+(A1+A2)) - χ(A0)*χ(A1+A2)) + χ(A0)*(χ(A1+A2) - χ(A1)*χ(A2))`!
        let p1 := χ R.ω P (A0 + (A1 + A2)) - χ R.ω P A0 * χ R.ω P (A1 + A2)
        let p2 := χ R.ω P A0 * (χ R.ω P (A1 + A2) - χ R.ω P A1 * χ R.ω P A2)
        have hsp : χ R.ω P (A0 + (A1 + A2)) - χ R.ω P A0 * (χ R.ω P A1 * χ R.ω P A2) ≈g p1 + p2 := by
          have h1 := GaussRat.mul_sub_eqv (χ R.ω P A0) (χ R.ω P (A1 + A2)) (χ R.ω P A1 * χ R.ω P A2)
          have qtel : ∀ a b m : QRat, a - b ≈q (a - m) + (m - b) := by
            intro a b m; unfold QRat.eqv
            change (a.num * (b.den : Int) - b.num * (a.den : Int)) * (((a.den * m.den) * (m.den * b.den) : Nat) : Int) =
              ((a.num * (m.den : Int) - m.num * (a.den : Int)) * ((m.den * b.den : Nat) : Int) +
               (m.num * (b.den : Int) - b.num * (m.den : Int)) * ((a.den * m.den : Nat) : Int)) * ((a.den * b.den : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          let Mχ := χ R.ω P A0 * χ R.ω P (A1 + A2)
          have hmid : χ R.ω P (A0 + (A1 + A2)) - χ R.ω P A0 * (χ R.ω P A1 * χ R.ω P A2) ≈g
              p1 + (Mχ - χ R.ω P A0 * (χ R.ω P A1 * χ R.ω P A2)) :=
            ⟨qtel _ _ Mχ.re, qtel _ _ Mχ.im⟩
          exact GaussRat.eqv_trans hmid (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (GaussRat.eqv_symm h1))
        have hp1 : p1.normSq ≤ (R.ω.pow P - GaussRat.one).normSq := χ_add_approx R.unit P hPpos A0 (A1 + A2)
        have hp2 : p2.normSq ≤ (R.ω.pow P - GaussRat.one).normSq := by
          have hm := normSq_mul (χ R.ω P A0) (χ R.ω P (A1 + A2) - χ R.ω P A1 * χ R.ω P A2)
          have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (χ_normSq R.unit P A0) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
          exact QRat.le_of_eqv_left h1 (χ_add_approx R.unit P hPpos A1 A2)
        have hχ_bd : (χ R.ω P (A0 + (A1 + A2)) - χ R.ω P A0 * (χ R.ω P A1 * χ R.ω P A2)).normSq ≤
            QRat.ofNat 8 * (R.ω.pow P - GaussRat.one).normSq := by
          have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) (normSq_add_le_two p1 p2)
          have hcomb := QRat.add_le_add
            (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hp1)
            (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hp2)
          have h48 : QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq + QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq ≤
              QRat.ofNat 8 * (R.ω.pow P - GaussRat.one).normSq := by
            have hnn := GaussRat.normSq_nonneg (R.ω.pow P - GaussRat.one)
            let W := (R.ω.pow P - GaussRat.one).normSq
            have hWd := QRat.den_int_pos W
            change (0 : Int) * (W.den : Int) ≤ W.num * 1 at hnn
            change ((2 * W.num) * ((1 * W.den : Nat) : Int) + (2 * W.num) * ((1 * W.den : Nat) : Int)) * ((1 * W.den : Nat) : Int) ≤
              (8 * W.num) * (((1 * W.den) * (1 * W.den) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]
            have hWnn : (0 : Int) ≤ W.num := by omega
            have hpos := Int.mul_nonneg hWnn (Int.mul_nonneg (Int.le_of_lt hWd) (Int.le_of_lt hWd))
            grind
          exact QRat.le_trans htri (QRat.le_trans hcomb h48)
        have hcoef : (ofReal (fun z => g z * g ((z + s + a₀) % P)) t).normSq ≤ QRat.one := by
          have hab := qAbs_mul_le_one (hg_bd t) (hg_bd ((t + s + a₀) % P))
          have hsq := QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv _))
            (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) hab) (by decide : QRat.one * QRat.one ≈q QRat.one))
          have hof : (ofReal (fun z => g z * g ((z + s + a₀) % P)) t).normSq ≈q (g t * g ((t + s + a₀) % P)) * (g t * g ((t + s + a₀) % P)) := by
            unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let a := g t * g ((t + s + a₀) % P)
            change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
              (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          exact QRat.le_of_eqv_left hof hsq
        have hm := normSq_mul (ofReal (fun z => g z * g ((z + s + a₀) % P)) t)
          (χ R.ω P (A0 + (A1 + A2)) - χ R.ω P A0 * (χ R.ω P A1 * χ R.ω P A2))
        have h1 := QRat.mul_le_mul_of_nonneg_right hcoef
          (GaussRat.normSq_nonneg (χ R.ω P (A0 + (A1 + A2)) - χ R.ω P A0 * (χ R.ω P A1 * χ R.ω P A2)))
        exact QRat.le_trans (QRat.le_of_eqv_left hm (QRat.le_of_eqv_right h1 (QRat.one_mul_eqv _))) hχ_bd
      have hsum := rSum_le_of_le_const (List.range P) ht
      rw [List.length_range] at hsum
      have hbd := QRat.le_trans (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsub) hcs)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
      have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hbd
      have hre : QRat.ofNat (E * E) * (QRat.ofNat P * (QRat.ofNat P * (QRat.ofNat 8 * (R.ω.pow P - GaussRat.one).normSq))) ≈q
          QRat.ofNat (8 * P * P) * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
        unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
        change (((E * E : Nat) : Int) * ((P : Int) * ((P : Int) * (8 * W.num)))) * ((1 * (1 * W.den) : Nat) : Int) =
          (((8 * P * P : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * (1 * (1 * W.den))) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_trans (QRat.le_of_eqv_right hmul hre)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (8 * P * P)) R.pow_P_close) (QRat.mul_one_eqv _))
    -- From `|U - V|² ≤ 8 P² / E²` and `|U|², |V|² ≤ P²`: `E * (|U|² - |V|²) ≤ 8 P²`!
    have hU_le : U.normSq ≤ QRat.ofNat (P * P) := by
      have hcs := normSq_gSum_le_rSum (List.range P) (fun x => ofReal (diffFunc P h_s f) x * χ R.ω P (u_s * x))
      rw [List.length_range] at hcs
      have ht : ∀ x ∈ List.range P, (ofReal (diffFunc P h_s f) x * χ R.ω P (u_s * x)).normSq ≤ QRat.one := fun x hx => by
        have hm := normSq_mul (ofReal (diffFunc P h_s f) x) (χ R.ω P (u_s * x))
        have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P _)) (QRat.mul_one_eqv _))
        have hd := diffFunc_unit (h := h_s) hPpos hf_bd x (List.mem_range.mp hx)
        have hsq := QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv _))
          (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) hd) (by decide : QRat.one * QRat.one ≈q QRat.one))
        have hof : (ofReal (diffFunc P h_s f) x).normSq ≈q diffFunc P h_s f x * diffFunc P h_s f x := by
          unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let c := diffFunc P h_s f x
          change ((c.num * c.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((c.den * c.den : Nat) : Int)) * ((c.den * c.den : Nat) : Int) =
            (c.num * c.num) * (((c.den * c.den) * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hof) hsq
      have hsum := rSum_le_of_le_const (List.range P) ht
      rw [List.length_range] at hsum
      exact QRat.le_of_eqv_right (QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)) (by
        unfold QRat.eqv QRat.ofNat QRat.one
        change ((P : Int) * ((P : Int) * 1)) * 1 = ((P * P : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind)
    have hV_le : V.normSq ≤ QRat.ofNat (P * P) := by
      have hcs := normSq_gSum_le_rSum (List.range P) (fun t => g₁ t * g₂ ((t + s) % P))
      rw [List.length_range] at hcs
      have ht : ∀ t ∈ List.range P, (g₁ t * g₂ ((t + s) % P)).normSq ≤ QRat.one := fun t _ => by
        have hm := normSq_mul (g₁ t) (g₂ ((t + s) % P))
        have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (g₁ t)) (hg2_bd ((t + s) % P))
        have h2 := QRat.mul_le_mul_of_nonneg_right (hg1_bd t) (by decide : QRat.zero ≤ QRat.one)
        exact QRat.le_of_eqv_left hm (QRat.le_trans h1 (QRat.le_of_eqv_right h2 (by decide : QRat.one * QRat.one ≈q QRat.one)))
      have hsum := rSum_le_of_le_const (List.range P) ht
      rw [List.length_range] at hsum
      exact QRat.le_of_eqv_left hV_norm (QRat.le_of_eqv_right
        (QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)) (by
          unfold QRat.eqv QRat.ofNat QRat.one
          change ((P : Int) * ((P : Int) * 1)) * 1 = ((P * P : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind))
    have hdiff_UV : QRat.ofNat E * (U.normSq - V.normSq) ≤ QRat.ofNat (8 * P * P) :=
      normSq_sub_le_of_diff_bound hU_le hV_le hUV_diff (by grind)
    -- Combine `P² ≤ 8 K_u3 * U.normSq` with `E * (U.normSq - V.normSq) ≤ 8 P²` (using `128 * K_u3 ≤ E`)!
    have hE128 : 128 * K_u3 ≤ E := by
      have hK4 : K_u3 ≤ K_u3 ^ 4 := by
        calc K_u3 = K_u3 ^ 1 := (Nat.pow_one K_u3).symm
          _ ≤ K_u3 ^ 4 := Nat.pow_le_pow_right hK_u3 (by decide)
      have h1 : 128 * K_u3 ≤ 2 ^ 12 * P ^ 9 * 5 ^ P * K_u3 ^ 4 := by
        have hpos : 1 ≤ P ^ 9 * 5 ^ P := Nat.mul_pos (Nat.pow_pos hPpos) (Nat.pow_pos (by decide))
        have hm := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 128 ≤ 2 ^ 12) hpos) hK4; grind
      omega
    have hV_lb : QRat.ofNat (P * P) ≤ QRat.ofNat (16 * K_u3) * V.normSq := by
      change ((P * P : Nat) : Int) * ((1 * U.normSq.den : Nat) : Int) ≤ (((8 * K_u3 : Nat) : Int) * U.normSq.num) * 1 at hheavy
      change ((E : Int) * (U.normSq.num * (V.normSq.den : Int) - V.normSq.num * (U.normSq.den : Int))) * 1 ≤
        ((8 * P * P : Nat) : Int) * ((1 * (U.normSq.den * V.normSq.den) : Nat) : Int) at hdiff_UV
      change ((P * P : Nat) : Int) * ((1 * V.normSq.den : Nat) : Int) ≤ (((16 * K_u3 : Nat) : Int) * V.normSq.num) * 1
      have hUd := QRat.den_int_pos U.normSq; have hVd := QRat.den_int_pos V.normSq
      have hEint : (0 : Int) < (E : Int) := by omega
      simp only [Int.natCast_mul, Int.natCast_one] at hheavy hdiff_UV ⊢
      have hm1 := Int.mul_le_mul_of_nonneg_left hdiff_UV (by omega : (0 : Int) ≤ 16 * (K_u3 : Int))
      have hm2 := Int.mul_le_mul_of_nonneg_left hheavy (Int.mul_nonneg (Int.le_of_lt hEint) (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) (Int.le_of_lt hVd)))
      have hm3 : (128 * (K_u3 : Int)) * ((P : Int) * (P : Int)) ≤ (E : Int) * ((P : Int) * (P : Int)) := by
        have ha : (128 * (K_u3 : Int)) ≤ (E : Int) := by have := Int.ofNat_le.mpr hE128; simp only [Int.natCast_mul] at this; exact this
        exact Int.mul_le_mul_of_nonneg_right ha (Int.mul_nonneg (by omega) (by omega))
      have hm4 := Int.mul_le_mul_of_nonneg_right hm3 (Int.mul_nonneg (Int.le_of_lt hUd) (Int.le_of_lt hVd))
      have hstep : (E : Int) * (((P : Int) * (P : Int)) * (V.normSq.den : Int)) * (U.normSq.den : Int) ≤
          (E : Int) * ((16 * (K_u3 : Int)) * V.normSq.num) * (U.normSq.den : Int) := by grind
      have hres := Int.le_of_mul_le_mul_left (Int.le_of_mul_le_mul_right hstep hUd) hEint; grind
    exact QRat.le_of_eqv_right hV_lb (QRat.eqv_mul_congr (QRat.eqv_refl _) hV_norm)
  -- Step 5: Interval partition `I_j = [j*L, (j+1)*L)` (`j < M = P / L`) + `g₂_j` localization + Parseval!
  let M : Nat := P / L
  have hML_le : M * L ≤ P := Nat.div_mul_le_self P L
  have hM_pos : 1 ≤ M := by
    have : 1 * L ≤ P := by
      have h1 : 1 ≤ 64 * K_u3 * G := Nat.mul_pos (Nat.mul_pos (by decide) hK_u3) hG_pos
      have h2 := Nat.mul_le_mul_right L h1; dsimp only [G] at h2; omega
    dsimp only [M]; exact (Nat.le_div_iff_mul_le hL_pos).mpr this
  have hrem_lt : P - M * L < L := by
    dsimp only [M]; have hd := Nat.div_add_mod P L; have hm := Nat.mod_lt P hL_pos; rw [Nat.mul_comm] at hd; omega
  let g₁_j : Nat → Nat → GaussRat := fun j t => if j * L ≤ t ∧ t < (j + 1) * L then g₁ t else GaussRat.zero
  let g₂_j : Nat → Nat → GaussRat := fun j y => if subMod P y (j * L) ≤ 2 * L then g₂ y else GaussRat.zero
  let corr_j : Nat → Nat → GaussRat := fun j s => gSum (List.range P) (fun t => g₁_j j t * g₂_j j ((t + s) % P))
  -- Exact decomposition of `T_s s` for `s ∈ S_lin` (`s ≤ L`)!
  have hTs_split : ∀ s ∈ S_lin, (T_s s).normSq ≤
      QRat.ofNat (2 * M) * rSum (List.range M) (fun j => (corr_j j s).normSq) + QRat.ofNat (2 * L * L) := by
    intro s hs
    have hsL : s ≤ L := hS_leL s hs
    -- Split `List.range P` into `M` blocks of length `L` plus remainder `[M*L, P)`.
    let blk : Nat → GaussRat := fun j => gSum (List.range L) (fun u => g₁ (j * L + u) * g₂ ((j * L + u + s) % P))
    let rem : GaussRat := gSum (List.range (P - M * L)) (fun u => g₁ (M * L + u) * g₂ ((M * L + u + s) % P))
    have hsplit : T_s s ≈g gSum (List.range M) blk + rem := by
      -- Prove generic range chunking: `gSum (List.range (k * L)) h ≈g gSum (List.range k) (fun j => gSum (List.range L) (fun u => h (j * L + u)))`.
      have hchunk : ∀ (h : Nat → GaussRat) (k : Nat),
          gSum (List.range (k * L)) h ≈g gSum (List.range k) (fun j => gSum (List.range L) (fun u => h (j * L + u))) := by
        intro h k; induction k with
        | zero => simp [gSum]; exact GaussRat.eqv_refl _
        | succ m ih =>
          have hadd_range : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (fun u => a + u) := by
            intro a b; induction b with
            | zero => simp
            | succ n ihn => rw [← Nat.add_assoc, List.range_succ, ihn, List.range_succ, List.map_append, List.append_assoc]; rfl
          have hmL : (m + 1) * L = m * L + L := by rw [Nat.add_mul, Nat.one_mul]
          rw [hmL, hadd_range (m * L) L]
          have h1 := gSum_append (List.range (m * L)) ((List.range L).map (fun u => m * L + u)) h
          rw [gSum_map] at h1
          have h2 := GaussRat.eqv_symm (gSum_range_succ m (fun j => gSum (List.range L) (fun u => h (j * L + u))))
          exact GaussRat.eqv_trans h1 (GaussRat.eqv_trans (GaussRat.eqv_add_congr ih (GaussRat.eqv_refl _)) h2)
      have hadd_range : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (fun u => a + u) := by
        intro a b; induction b with
        | zero => simp
        | succ n ihn => rw [← Nat.add_assoc, List.range_succ, ihn, List.range_succ, List.map_append, List.append_assoc]; rfl
      have hP_eq : P = M * L + (P - M * L) := by omega
      have hrange_P : List.range P = List.range (M * L) ++ (List.range (P - M * L)).map (fun u => M * L + u) := by
        conv => lhs; rw [hP_eq, hadd_range (M * L) (P - M * L)]
      dsimp only [T_s]; rw [hrange_P]
      have h1 := gSum_append (List.range (M * L)) ((List.range (P - M * L)).map (fun u => M * L + u)) (fun t => g₁ t * g₂ ((t + s) % P))
      rw [gSum_map] at h1
      exact GaussRat.eqv_trans h1 (GaussRat.eqv_add_congr (hchunk _ M) (GaussRat.eqv_refl _))
    -- Show `blk j ≈g corr_j j s` for every `j < M` (because `s ≤ L` implies `subMod P ((j*L+u+s)%P) (j*L) = u + s ≤ 2*L`)!
    have hblk_eq : ∀ j ∈ List.range M, blk j ≈g corr_j j s := by
      intro j hj
      have hjM := List.mem_range.mp hj
      have h1_lt : (j + 1) * L ≤ P := by
        have : (j + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega); omega
      -- Split `List.range P = List.range (j*L) ++ [j*L .. (j+1)*L) ++ [(j+1)*L .. P)`!
      have hadd_range : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (fun u => a + u) := by
        intro a b; induction b with
        | zero => simp
        | succ n ihn => rw [← Nat.add_assoc, List.range_succ, ihn, List.range_succ, List.map_append, List.append_assoc]; rfl
      have hP_de : P = j * L + L + (P - (j + 1) * L) := by
        have hj1 : (j + 1) * L = j * L + L := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hzero_g : ∀ l : List Nat, (∀ t ∈ l, ¬ (j * L ≤ t ∧ t < (j + 1) * L)) →
          gSum l (fun t => g₁_j j t * g₂_j j ((t + s) % P)) ≈g GaussRat.zero := by
        intro l hnot; induction l with
        | nil => exact GaussRat.eqv_refl _
        | cons x xs ih =>
          simp only [gSum]
          have hx : g₁_j j x * g₂_j j ((x + s) % P) ≈g GaussRat.zero := by
            dsimp only [g₁_j]; simp only [hnot x (by simp), ite_false]
            have h0 : GaussRat.zero * g₂_j j ((x + s) % P) ≈g GaussRat.zero := by
              let z := g₂_j j ((x + s) % P); constructor
              · unfold GaussRat.zero QRat.zero QRat.eqv
                change ((0 * z.re.num) * ((1 * z.im.den : Nat) : Int) - (0 * z.im.num) * ((1 * z.re.den : Nat) : Int)) * 1 =
                  0 * (((1 * z.re.den) * (1 * z.im.den) : Nat) : Int); grind
              · unfold GaussRat.zero QRat.zero QRat.eqv
                change ((0 * z.im.num) * ((1 * z.re.den : Nat) : Int) + (0 * z.re.num) * ((1 * z.im.den : Nat) : Int)) * 1 =
                  0 * (((1 * z.im.den) * (1 * z.re.den) : Nat) : Int); grind
            exact h0
          exact GaussRat.eqv_trans (GaussRat.eqv_add_congr hx (ih (fun z hz => hnot z (by simp [hz])))) (GaussRat.zero_add_eqv _)
      have hcorr_exp : corr_j j s ≈g gSum (List.range L) (fun u => g₁_j j (j * L + u) * g₂_j j ((j * L + u + s) % P)) := by
        have hrange_P : List.range P = (List.range (j * L) ++ (List.range L).map (fun u => j * L + u)) ++
            (List.range (P - (j + 1) * L)).map (fun u => j * L + L + u) := by
          conv => lhs; rw [hP_de, hadd_range (j * L + L), hadd_range (j * L)]
        dsimp only [corr_j]; rw [hrange_P]
        have s1 := gSum_append (List.range (j * L) ++ (List.range L).map (fun u => j * L + u))
          ((List.range (P - (j + 1) * L)).map (fun u => j * L + L + u)) (fun t => g₁_j j t * g₂_j j ((t + s) % P))
        have s2 := gSum_append (List.range (j * L)) ((List.range L).map (fun u => j * L + u))
          (fun t => g₁_j j t * g₂_j j ((t + s) % P))
        rw [gSum_map] at s2
        have hz1 := hzero_g (List.range (j * L)) (fun t ht => by have := List.mem_range.mp ht; omega)
        have hz2 := hzero_g ((List.range (P - (j + 1) * L)).map (fun u => j * L + L + u)) (fun t ht => by
          rw [List.mem_map] at ht; obtain ⟨u, _, rfl⟩ := ht; rw [Nat.add_mul, Nat.one_mul]; omega)
        exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans (GaussRat.eqv_add_congr
          (GaussRat.eqv_trans s2 (GaussRat.eqv_trans (GaussRat.eqv_add_congr hz1 (GaussRat.eqv_refl _)) (GaussRat.zero_add_eqv _))) hz2)
          (GaussRat.add_zero_eqv _))
      have hmid : blk j ≈g gSum (List.range L) (fun u => g₁_j j (j * L + u) * g₂_j j ((j * L + u + s) % P)) := by
        apply gSum_eqv_congr (List.range L); intro u hu
        have huL := List.mem_range.mp hu
        have hin1 : j * L ≤ j * L + u ∧ j * L + u < (j + 1) * L := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hin2 : subMod P ((j * L + u + s) % P) (j * L) ≤ 2 * L := by
          have husP : u + s < P := by
            have : 2 * L < P := by
              have hKG : 1 ≤ K_u3 * G := Nat.mul_pos hK_u3 hG_pos
              have h1 : 3 ≤ 64 * K_u3 * G := by
                have h64 : 64 * K_u3 * G = 64 * (K_u3 * G) := by grind
                omega
              have h2 := Nat.mul_le_mul_right L h1; dsimp only [G] at h2; omega
            omega
          have hcan := subMod_addMod_cancel hPpos husP (j * L)
          have hrew : addMod P (u + s) (j * L) = (j * L + u + s) % P := by unfold addMod; congr 1; omega
          rw [hrew] at hcan; rw [hcan]; omega
        dsimp only [g₁_j, g₂_j]; simp only [hin1, hin2, ite_true]; exact GaussRat.eqv_refl _
      exact GaussRat.eqv_trans hmid (GaussRat.eqv_symm hcorr_exp)
    -- Apply `normSq_add_le_two` + `normSq_gSum_le_rSum`!
    have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit) (normSq_add_le_two (gSum (List.range M) blk) rem)
    have hcs_blk : (gSum (List.range M) blk).normSq ≤ QRat.ofNat M * rSum (List.range M) (fun j => (corr_j j s).normSq) := by
      have hc := normSq_gSum_le_rSum (List.range M) blk
      rw [List.length_range] at hc
      have heq := rSum_eqv_congr (List.range M) fun j hj => GaussRat.normSq_eqv_congr (hblk_eq j hj)
      exact QRat.le_of_eqv_right hc (QRat.eqv_mul_congr (QRat.eqv_refl _) heq)
    have hrem_bd : rem.normSq ≤ QRat.ofNat (L * L) := by
      have hc := normSq_gSum_le_rSum (List.range (P - M * L)) (fun u => g₁ (M * L + u) * g₂ ((M * L + u + s) % P))
      rw [List.length_range] at hc
      have ht : ∀ u ∈ List.range (P - M * L), (g₁ (M * L + u) * g₂ ((M * L + u + s) % P)).normSq ≤ QRat.one := fun u _ => by
        have hm := normSq_mul (g₁ (M * L + u)) (g₂ ((M * L + u + s) % P))
        have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (g₁ (M * L + u))) (hg2_bd ((M * L + u + s) % P))
        have h2 := QRat.mul_le_mul_of_nonneg_right (hg1_bd (M * L + u)) (by decide : QRat.zero ≤ QRat.one)
        exact QRat.le_of_eqv_left hm (QRat.le_trans h1 (QRat.le_of_eqv_right h2 (by decide : QRat.one * QRat.one ≈q QRat.one)))
      have hsum := rSum_le_of_le_const (List.range (P - M * L)) ht
      rw [List.length_range] at hsum
      have h1 := QRat.le_trans hc (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P - M * L)) hsum)
      exact QRat.le_trans h1 (by
        unfold QRat.ofNat QRat.one
        change (((P - M * L : Nat) : Int) * (((P - M * L : Nat) : Int) * 1)) * 1 ≤ ((L * L : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]
        have hm := Nat.mul_le_mul (Nat.le_of_lt hrem_lt) (Nat.le_of_lt hrem_lt)
        have hmi := Int.ofNat_le.mpr hm; simp only [Int.natCast_mul] at hmi; grind)
    have hcomb := QRat.le_trans htri (QRat.add_le_add
      (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hcs_blk)
      (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hrem_bd))
    have hre1 : QRat.ofInt 2 * (QRat.ofNat M * rSum (List.range M) (fun j => (corr_j j s).normSq)) ≈q
        QRat.ofNat (2 * M) * rSum (List.range M) (fun j => (corr_j j s).normSq) := by
      unfold QRat.eqv QRat.ofInt QRat.ofNat; let R := rSum (List.range M) (fun j => (corr_j j s).normSq)
      change (2 * ((M : Int) * R.num)) * ((1 * R.den : Nat) : Int) =
        (((2 * M : Nat) : Int) * R.num) * ((1 * (1 * R.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hre2 : QRat.ofInt 2 * QRat.ofNat (L * L) ≈q QRat.ofNat (2 * L * L) := by
      unfold QRat.eqv QRat.ofInt QRat.ofNat
      change (2 * ((L * L : Nat) : Int)) * 1 = ((2 * L * L : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right hcomb (QRat.eqv_add_congr hre1 hre2)
  -- Step 6: Sum over `s ∈ S_lin`, subtract `2 L²`, extend `S_lin ⊆ [0, P)` to `List.range P`, and apply `cross_corr_parseval_bound`!
  let rMax_j : Nat → Nat := fun j => qArgmax (List.range P) (fun r => (dft R.ω P (g₁_j j) r).normSq)
  let β : Nat → Nat := fun j => (b₀ + rMax_j j) % P
  have hrange_ne : List.range P ≠ [] := fun h => by
    have := congrArg List.length h; rw [List.length_range] at this; simp at this; omega
  have hβ_lt : ∀ j, j < P / L → β j < P := fun j _ => Nat.mod_lt _ hPpos
  -- Bound `∑_{j < M} ∑_{s < P} |corr_j j s|²` from below via `hTs_lb` + `hTs_split`!
  have hS_sub_range : ∀ (h : Nat → QRat), (∀ s < P, QRat.zero ≤ h s) →
      rSum S_lin h ≤ rSum (List.range P) h := by
    intro h hnn
    have hS_ltP : ∀ s ∈ S_lin, s < P := fun s hs => by
      have hsL := hS_leL s hs
      have hLP : L < P := by
        have hKG : 1 ≤ K_u3 * G := Nat.mul_pos hK_u3 hG_pos
        have h1 : 2 ≤ 64 * K_u3 * G := by
          have h64 : 64 * K_u3 * G = 64 * (K_u3 * G) := by grind
          omega
        have h2 := Nat.mul_le_mul_right L h1; dsimp only [G] at h2; omega
      omega
    have hgen : ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → (∀ x ∈ l₂, QRat.zero ≤ h x) →
        rSum l₁ h ≤ rSum l₂ h := by
      intro l₁; induction l₁ with
      | nil => intro l₂ _ _ h2; exact rSum_nonneg l₂ h2
      | cons a as ih =>
        intro l₂ hnd hsub h2
        have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
        have ha_mem : a ∈ l₂ := hsub a (by simp)
        obtain ⟨la, lb, rfl⟩ := List.append_of_mem ha_mem
        have hsub' : ∀ x ∈ as, x ∈ la ++ lb := fun x hx => by
          have hm := hsub x (by simp [hx])
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          rcases hm with h1 | rfl | h3
          · exact Or.inl h1
          · exact absurd hx hna
          · exact Or.inr h3
        have h2' : ∀ x ∈ la ++ lb, QRat.zero ≤ h x := fun x hx =>
          h2 x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; rcases hx with h1 | h3; exact Or.inl h1; exact Or.inr (Or.inr h3))
        have hrec := ih (la ++ lb) hnd' hsub' h2'
        have hperm : rSum (la ++ a :: lb) h ≈q h a + rSum (la ++ lb) h := by
          have s1 := rSum_append la (a :: lb) h
          have s2 : rSum la h + (h a + rSum lb h) ≈q h a + (rSum la h + rSum lb h) :=
            QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _))
              (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv _ _) (QRat.eqv_refl _)) (QRat.add_assoc_eqv _ _ _))
          exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_symm (rSum_append la lb h))))
        exact QRat.le_of_eqv_right (QRat.add_le_add (QRat.le_refl (h a)) hrec) (QRat.eqv_symm hperm)
    exact hgen S_lin (List.range P) hS_nd (fun s hs => List.mem_range.mpr (hS_ltP s hs)) (fun s hs => hnn s (List.mem_range.mp hs))
  have hdouble_lb : QRat.ofNat (L * P * P) ≤
      QRat.ofNat (64 * K_u3 * G * M) * rSum (List.range M) (fun j => rSum (List.range P) (fun s => (corr_j j s).normSq)) := by
    have hsum_lb := rSum_le_rSum S_lin hTs_lb
    have hsum_ub := rSum_le_rSum S_lin hTs_split
    have h1 := QRat.le_trans hsum_lb (QRat.le_of_eqv_left (rSum_mul_left S_lin (QRat.ofNat (16 * K_u3)) (fun s => (T_s s).normSq))
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (16 * K_u3)) hsum_ub))
    have hLHS := rSum_const S_lin (QRat.ofNat (P * P))
    have hRHS_add := rSum_add S_lin (fun s => QRat.ofNat (2 * M) * rSum (List.range M) (fun j => (corr_j j s).normSq))
      (fun _ => QRat.ofNat (2 * L * L))
    have hRHS_p1 := rSum_mul_left S_lin (QRat.ofNat (2 * M)) (fun s => rSum (List.range M) (fun j => (corr_j j s).normSq))
    have hRHS_p2 := rSum_const S_lin (QRat.ofNat (2 * L * L))
    have hswap := rSum_swap S_lin (List.range M) (fun s j => (corr_j j s).normSq)
    have hext := rSum_le_rSum (List.range M) (fun j _ => hS_sub_range (fun s => (corr_j j s).normSq) (fun _ _ => GaussRat.normSq_nonneg _))
    let Z := rSum (List.range M) (fun j => rSum (List.range P) (fun s => (corr_j j s).normSq))
    have hstep1 : QRat.ofNat S_lin.length * QRat.ofNat (P * P) ≤
        QRat.ofNat (16 * K_u3) * (QRat.ofNat (2 * M) * Z + QRat.ofNat S_lin.length * QRat.ofNat (2 * L * L)) := by
      have hsub1 := QRat.le_of_eqv_left (QRat.eqv_symm hLHS) (QRat.le_of_eqv_right h1
        (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_trans hRHS_add (QRat.eqv_add_congr (QRat.eqv_trans hRHS_p1
          (QRat.eqv_mul_congr (QRat.eqv_refl _) hswap)) hRHS_p2))))
      exact QRat.le_trans hsub1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (16 * K_u3))
        (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (2 * M)) hext) (QRat.le_refl _)))
    -- Note `16 * K_u3 * (2 * L * L) * 2 ≤ P * P` because `64 * K_u3 * G * L ≤ P` ⇒ `64 * K_u3 * L² ≤ P²`!
    have hL2_small : 64 * K_u3 * (L * L) ≤ P * P := by
      have h1 : 64 * K_u3 * L ≤ P := by
        have ha := Nat.mul_le_mul_left (64 * K_u3) (Nat.le_mul_of_pos_left L hG_pos)
        dsimp only [G] at ha; grind
      have h2 : L ≤ P := by
        have ha : L ≤ 64 * K_u3 * L := Nat.le_mul_of_pos_left L (by omega)
        omega
      have h3 := Nat.mul_le_mul h1 h2; grind
    -- Subtract `16 * K_u3 * S_lin.length * (2 * L * L) ≤ (1/2) * S_lin.length * P * P`, then multiply by `G` (since `L ≤ G * S_lin.length`)!
    have hS_pos : 1 ≤ S_lin.length := by
      by_cases h0 : S_lin.length = 0
      · rw [h0, Nat.mul_zero] at hS_dens; omega
      · omega
    change ((S_lin.length : Int) * ((P * P : Nat) : Int)) * ((1 * ((1 * Z.den) * (1 * 1)) : Nat) : Int) ≤
      (((16 * K_u3 : Nat) : Int) * ((((2 * M : Nat) : Int) * Z.num) * ((1 * 1 : Nat) : Int) +
        ((S_lin.length : Int) * ((2 * L * L : Nat) : Int)) * ((1 * Z.den : Nat) : Int))) * ((1 * 1 : Nat) : Int) at hstep1
    change ((L * P * P : Nat) : Int) * ((1 * Z.den : Nat) : Int) ≤ (((64 * K_u3 * G * M : Nat) : Int) * Z.num) * 1
    have hZd := QRat.den_int_pos Z
    have hL2_i : (64 * (K_u3 : Int)) * ((L : Int) * (L : Int)) ≤ (P : Int) * (P : Int) := by
      have := Int.ofNat_le.mpr hL2_small; simp only [Int.natCast_mul] at this; grind
    have hG_S : (L : Int) ≤ (G : Int) * (S_lin.length : Int) := by
      have hnat : L ≤ G * S_lin.length := by dsimp only [G, gowersG, K_E] at hS_dens ⊢; omega
      have := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at this; exact this
    simp only [Int.natCast_mul, Int.natCast_one] at hstep1 ⊢
    have h1 := Int.mul_le_mul_of_nonneg_right hL2_i (Int.mul_nonneg (Int.natCast_nonneg S_lin.length) (Int.le_of_lt hZd))
    have h2 : (S_lin.length : Int) * ((P : Int) * (P : Int)) * (Z.den : Int) ≤ (64 * (K_u3 : Int) * (M : Int)) * Z.num := by grind
    have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg G)
    have h4 := Int.mul_le_mul_of_nonneg_right hG_S (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg P) (Int.natCast_nonneg P)) (Int.le_of_lt hZd))
    grind
  -- Step 7: Apply `cross_corr_parseval_bound` to each `j < M` (`S₂ := 3 * L`), and connect `dft g₁_j (rMax_j j)` to `gSum`!
  have hE_big : 16 * P ^ 5 * 5 ^ P ≤ E * P := by
    have hp59 : P ^ 5 ≤ P ^ 9 := Nat.pow_le_pow_right hPpos (by omega)
    have h1 : 16 * P ^ 5 * 5 ^ P ≤ 2 ^ 20 * P ^ 9 * 5 ^ P * K_u3 ^ 4 * G := by
      have ha : 1 ≤ K_u3 ^ 4 * G := Nat.mul_pos (Nat.pow_pos hK_u3) hG_pos
      have hb := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 16 ≤ 2 ^ 20) hp59) (Nat.le_mul_of_pos_right (5 ^ P) ha)
      grind
    exact Nat.le_trans h1 (Nat.le_trans hE (Nat.le_mul_of_pos_right E hPpos))
  have hcross_j : ∀ j ∈ List.range M,
      QRat.ofNat E * (rSum (List.range P) (fun s => (corr_j j s).normSq) -
        QRat.ofNat (6 * L) * (dft R.ω P (g₁_j j) (rMax_j j)).normSq) ≤ QRat.ofNat (32 * P ^ 6 * 5 ^ P) := by
    intro j _
    have hu_bd : ∀ t, t < P → (g₁_j j t).normSq ≤ QRat.one := fun t _ => by
      dsimp only [g₁_j]; split
      · exact hg1_bd t
      · decide
    have hv_bd : ∀ y, y < P → (g₂_j j y).normSq ≤ QRat.one := fun y _ => by
      dsimp only [g₂_j]; split
      · exact hg2_bd y
      · decide
    have hv_l2 : rSum (List.range P) (fun y => (g₂_j j y).normSq) ≤ QRat.ofNat (3 * L) := by
      have ht : ∀ y ∈ List.range P, (g₂_j j y).normSq ≤ if subMod P y (j * L) ≤ 2 * L then QRat.one else QRat.zero := fun y _ => by
        dsimp only [g₂_j]; split
        · exact hg2_bd y
        · decide
      have h1 := rSum_le_rSum (List.range P) ht
      -- Reindex `y = (u + j * L) % P` so `subMod P y (j * L) = u`!
      have h2 := QRat.eqv_symm (rSum_shift_range hPpos (j * L) (fun y => if subMod P y (j * L) ≤ 2 * L then QRat.one else QRat.zero))
      have h3 : rSum (List.range P) (fun u => if subMod P ((u + j * L) % P) (j * L) ≤ 2 * L then QRat.one else QRat.zero) ≈q
          rSum (List.range P) (fun u => if u < 2 * L + 1 then QRat.one else QRat.zero) := by
        apply rSum_eqv_congr (List.range P); intro u hu
        have hcan := subMod_addMod_cancel hPpos (List.mem_range.mp hu) (j * L)
        change subMod P ((u + j * L) % P) (j * L) = u at hcan
        rw [hcan]
        by_cases hle : u ≤ 2 * L
        · have hlt : u < 2 * L + 1 := by omega
          simp only [hle, hlt, ite_true]; exact QRat.eqv_refl _
        · have hlt : ¬ u < 2 * L + 1 := by omega
          simp only [hle, hlt, ite_false]; exact QRat.eqv_refl _
      have hmin : min P (2 * L + 1) ≤ 3 * L := by omega
      have h4 := QRat.le_of_eqv_right h1 (QRat.eqv_trans h2 (QRat.eqv_trans h3 (rSum_indicator_lt P (2 * L + 1))))
      exact QRat.le_trans h4 (by
        unfold QRat.ofNat; change ((min P (2 * L + 1) : Nat) : Int) * 1 ≤ ((3 * L : Nat) : Int) * 1; omega)
    have hcr := cross_corr_parseval_bound hP3 hE1 R (g₁_j j) (g₂_j j) hu_bd hv_bd hv_l2 (by omega) hE_big
    have h6 : 2 * (3 * L) = 6 * L := by grind
    rw [h6] at hcr; exact hcr
  -- Step 8: Compare `(dft R.ω P (g₁_j j) (rMax_j j)).normSq` with `|∑_{u < L} g(jL+u) χ(c_neg (jL+u)² + β j (jL+u))|²`!
  let Q_j : Nat → GaussRat := fun j =>
    gSum (List.range L) (fun u =>
      ofReal g (j * L + u) * χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u)))
  have hdft_to_Q : ∀ j ∈ List.range M,
      QRat.ofNat E * ((dft R.ω P (g₁_j j) (rMax_j j)).normSq - (Q_j j).normSq) ≤ QRat.ofNat (4 * L * L) := by
    intro j hj
    have hjM := List.mem_range.mp hj
    have h1_lt : (j + 1) * L ≤ P := by
      have : (j + 1) * L ≤ M * L := Nat.mul_le_mul_right L (by omega); omega
    let D_j := dft R.ω P (g₁_j j) (rMax_j j)
    -- Collapse `D_j` onto `[j*L, (j+1)*L)`!
    have hDj_exp : D_j ≈g gSum (List.range L) (fun u =>
        ofReal g (j * L + u) * (χ R.ω P (b₀ * (j * L + u) + c_neg * ((j * L + u) * (j * L + u))) * χ R.ω P (rMax_j j * (j * L + u)))) := by
      have hadd_range : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (fun u => a + u) := by
        intro a b; induction b with
        | zero => simp
        | succ n ihn => rw [← Nat.add_assoc, List.range_succ, ihn, List.range_succ, List.map_append, List.append_assoc]; rfl
      have hP_de : P = j * L + L + (P - (j + 1) * L) := by
        have hj1 : (j + 1) * L = j * L + L := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hzero_g : ∀ l : List Nat, (∀ t ∈ l, ¬ (j * L ≤ t ∧ t < (j + 1) * L)) →
          gSum l (fun t => g₁_j j t * χ R.ω P (rMax_j j * t)) ≈g GaussRat.zero := by
        intro l hnot; induction l with
        | nil => exact GaussRat.eqv_refl _
        | cons x xs ih =>
          simp only [gSum]
          have hx : g₁_j j x * χ R.ω P (rMax_j j * x) ≈g GaussRat.zero := by
            dsimp only [g₁_j]; simp only [hnot x (by simp), ite_false]
            let z := χ R.ω P (rMax_j j * x); constructor
            · unfold GaussRat.zero QRat.zero QRat.eqv
              change ((0 * z.re.num) * ((1 * z.im.den : Nat) : Int) - (0 * z.im.num) * ((1 * z.re.den : Nat) : Int)) * 1 =
                0 * (((1 * z.re.den) * (1 * z.im.den) : Nat) : Int); grind
            · unfold GaussRat.zero QRat.zero QRat.eqv
              change ((0 * z.im.num) * ((1 * z.re.den : Nat) : Int) + (0 * z.re.num) * ((1 * z.im.den : Nat) : Int)) * 1 =
                0 * (((1 * z.im.den) * (1 * z.re.den) : Nat) : Int); grind
          exact GaussRat.eqv_trans (GaussRat.eqv_add_congr hx (ih (fun z hz => hnot z (by simp [hz])))) (GaussRat.zero_add_eqv _)
      have hrange_P : List.range P = (List.range (j * L) ++ (List.range L).map (fun u => j * L + u)) ++
          (List.range (P - (j + 1) * L)).map (fun u => j * L + L + u) := by
        conv => lhs; rw [hP_de, hadd_range (j * L + L), hadd_range (j * L)]
      dsimp only [D_j, dft]; rw [hrange_P]
      have s1 := gSum_append (List.range (j * L) ++ (List.range L).map (fun u => j * L + u))
        ((List.range (P - (j + 1) * L)).map (fun u => j * L + L + u)) (fun t => g₁_j j t * χ R.ω P (rMax_j j * t))
      have s2 := gSum_append (List.range (j * L)) ((List.range L).map (fun u => j * L + u))
        (fun t => g₁_j j t * χ R.ω P (rMax_j j * t))
      rw [gSum_map] at s2
      have hz1 := hzero_g (List.range (j * L)) (fun t ht => by have := List.mem_range.mp ht; omega)
      have hz2 := hzero_g ((List.range (P - (j + 1) * L)).map (fun u => j * L + L + u)) (fun t ht => by
        rw [List.mem_map] at ht; obtain ⟨u, _, rfl⟩ := ht; rw [Nat.add_mul, Nat.one_mul]; omega)
      have hmid : gSum (List.range L) (fun u => g₁_j j (j * L + u) * χ R.ω P (rMax_j j * (j * L + u))) ≈g
          gSum (List.range L) (fun u => ofReal g (j * L + u) *
            (χ R.ω P (b₀ * (j * L + u) + c_neg * ((j * L + u) * (j * L + u))) * χ R.ω P (rMax_j j * (j * L + u)))) := by
        apply gSum_eqv_congr (List.range L); intro u hu
        have huL := List.mem_range.mp hu
        have hin : j * L ≤ j * L + u ∧ j * L + u < (j + 1) * L := by rw [Nat.add_mul, Nat.one_mul]; omega
        dsimp only [g₁_j, g₁]; simp only [hin]
        exact GaussRat.mul_assoc_eqv _ _ _
      exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans (GaussRat.eqv_add_congr
        (GaussRat.eqv_trans s2 (GaussRat.eqv_trans (GaussRat.eqv_add_congr hz1 hmid) (GaussRat.zero_add_eqv _))) hz2)
        (GaussRat.add_zero_eqv _))
    have hDQ_diff : QRat.ofNat (E * E) * (D_j - Q_j j).normSq ≤ QRat.ofNat (L * L) := by
      have hsub : D_j - Q_j j ≈g gSum (List.range L) (fun u => ofReal g (j * L + u) *
          (χ R.ω P (b₀ * (j * L + u) + c_neg * ((j * L + u) * (j * L + u))) * χ R.ω P (rMax_j j * (j * L + u)) -
           χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u)))) := by
        have s1 := GaussRat.eqv_sub_congr hDj_exp (GaussRat.eqv_refl (Q_j j))
        have s2 := GaussRat.eqv_symm (gSum_sub (List.range L)
          (fun u => ofReal g (j * L + u) * (χ R.ω P (b₀ * (j * L + u) + c_neg * ((j * L + u) * (j * L + u))) * χ R.ω P (rMax_j j * (j * L + u))))
          (fun u => ofReal g (j * L + u) * χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u))))
        have s3 := gSum_eqv_congr (List.range L) fun u _ => GaussRat.eqv_symm (GaussRat.mul_sub_eqv
          (ofReal g (j * L + u))
          (χ R.ω P (b₀ * (j * L + u) + c_neg * ((j * L + u) * (j * L + u))) * χ R.ω P (rMax_j j * (j * L + u)))
          (χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u))))
        exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
      have hcs := normSq_gSum_le_rSum (List.range L) (fun u => ofReal g (j * L + u) *
          (χ R.ω P (b₀ * (j * L + u) + c_neg * ((j * L + u) * (j * L + u))) * χ R.ω P (rMax_j j * (j * L + u)) -
           χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u))))
      rw [List.length_range] at hcs
      have ht : ∀ u ∈ List.range L,
          (ofReal g (j * L + u) *
            (χ R.ω P (b₀ * (j * L + u) + c_neg * ((j * L + u) * (j * L + u))) * χ R.ω P (rMax_j j * (j * L + u)) -
             χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u)))).normSq ≤
          (R.ω.pow P - GaussRat.one).normSq := by
        intro u _
        let t := j * L + u
        have hmod : (c_neg * (t * t) + β j * t) % P = (b₀ * t + c_neg * (t * t) + rMax_j j * t) % P := by
          dsimp only [β]
          calc (c_neg * (t * t) + ((b₀ + rMax_j j) % P) * t) % P
              = (c_neg * (t * t) + (b₀ + rMax_j j) * t) % P := by
                rw [Nat.add_mod (c_neg * (t * t)), Nat.mod_mul_mod, ← Nat.add_mod]
            _ = (b₀ * t + c_neg * (t * t) + rMax_j j * t) % P := by congr 1; grind
        have hχ_eq : χ R.ω P (c_neg * (t * t) + β j * t) = χ R.ω P (b₀ * t + c_neg * (t * t) + rMax_j j * t) := by
          unfold χ; rw [hmod]
        change (ofReal g t * (χ R.ω P (b₀ * t + c_neg * (t * t)) * χ R.ω P (rMax_j j * t) - χ R.ω P (c_neg * (t * t) + β j * t))).normSq ≤ _
        rw [hχ_eq]
        have hm := normSq_mul (ofReal g t)
          (χ R.ω P (b₀ * t + c_neg * (t * t)) * χ R.ω P (rMax_j j * t) - χ R.ω P (b₀ * t + c_neg * (t * t) + rMax_j j * t))
        have hgt : (ofReal g t).normSq ≤ QRat.one := by
          have hsq := QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv (g t)))
            (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) (hg_bd t)) (by decide : QRat.one * QRat.one ≈q QRat.one))
          have hof : (ofReal g t).normSq ≈q g t * g t := by
            unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let a := g t
            change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
              (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          exact QRat.le_of_eqv_left hof hsq
        have h1 := QRat.mul_le_mul_of_nonneg_right hgt
          (GaussRat.normSq_nonneg (χ R.ω P (b₀ * t + c_neg * (t * t)) * χ R.ω P (rMax_j j * t) - χ R.ω P (b₀ * t + c_neg * (t * t) + rMax_j j * t)))
        exact QRat.le_trans (QRat.le_of_eqv_left hm (QRat.le_of_eqv_right h1 (QRat.one_mul_eqv _)))
          (χ_mul_sub_χ_add_normSq hP3 R (b₀ * t + c_neg * (t * t)) (rMax_j j * t))
      have hsum := rSum_le_of_le_const (List.range L) ht
      rw [List.length_range] at hsum
      have hbd := QRat.le_trans (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsub) hcs)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L) hsum)
      have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hbd
      have hre : QRat.ofNat (E * E) * (QRat.ofNat L * (QRat.ofNat L * (R.ω.pow P - GaussRat.one).normSq)) ≈q
          QRat.ofNat (L * L) * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
        unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
        change (((E * E : Nat) : Int) * ((L : Int) * ((L : Int) * W.num))) * ((1 * (1 * W.den) : Nat) : Int) =
          (((L * L : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * (1 * W.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_trans (QRat.le_of_eqv_right hmul hre)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (L * L)) R.pow_P_close) (QRat.mul_one_eqv _))
    have hDj_le : D_j.normSq ≤ QRat.ofNat (L * L) := by
      have hc := normSq_gSum_le_rSum (List.range L) (fun u =>
        ofReal g (j * L + u) * (χ R.ω P (b₀ * (j * L + u) + c_neg * ((j * L + u) * (j * L + u))) * χ R.ω P (rMax_j j * (j * L + u))))
      rw [List.length_range] at hc
      have ht : ∀ u ∈ List.range L, (ofReal g (j * L + u) *
          (χ R.ω P (b₀ * (j * L + u) + c_neg * ((j * L + u) * (j * L + u))) * χ R.ω P (rMax_j j * (j * L + u)))).normSq ≤ QRat.one := fun u _ => by
        let t := j * L + u
        have hm1 := normSq_mul (ofReal g t) (χ R.ω P (b₀ * t + c_neg * (t * t)) * χ R.ω P (rMax_j j * t))
        have hm2 := normSq_mul (χ R.ω P (b₀ * t + c_neg * (t * t))) (χ R.ω P (rMax_j j * t))
        have hχ1 := QRat.eqv_trans hm2 (QRat.eqv_trans (QRat.eqv_mul_congr (χ_normSq R.unit P _) (χ_normSq R.unit P _)) (by decide : QRat.one * QRat.one ≈q QRat.one))
        have h1 := QRat.eqv_trans hm1 (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hχ1) (QRat.mul_one_eqv _))
        have hsq := QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv (g t)))
          (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) (hg_bd t)) (by decide : QRat.one * QRat.one ≈q QRat.one))
        have hof : (ofReal g t).normSq ≈q g t * g t := by
          unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let a := g t
          change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
            (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hof) hsq
      have hsum := rSum_le_of_le_const (List.range L) ht
      rw [List.length_range] at hsum
      exact QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hDj_exp)
        (QRat.le_of_eqv_right (QRat.le_trans hc (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L) hsum)) (by
          unfold QRat.eqv QRat.ofNat QRat.one
          change ((L : Int) * ((L : Int) * 1)) * 1 = ((L * L : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind))
    have hQj_le : (Q_j j).normSq ≤ QRat.ofNat (L * L) := by
      have hc := normSq_gSum_le_rSum (List.range L) (fun u =>
        ofReal g (j * L + u) * χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u)))
      rw [List.length_range] at hc
      have ht : ∀ u ∈ List.range L, (ofReal g (j * L + u) * χ R.ω P (c_neg * ((j * L + u) * (j * L + u)) + β j * (j * L + u))).normSq ≤ QRat.one := fun u _ => by
        let t := j * L + u
        have hm := normSq_mul (ofReal g t) (χ R.ω P (c_neg * (t * t) + β j * t))
        have h1 := QRat.eqv_trans hm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P _)) (QRat.mul_one_eqv _))
        have hsq := QRat.le_of_eqv_left (QRat.eqv_symm (qAbs_sq_eqv (g t)))
          (QRat.le_of_eqv_right (qrat_sq_le_sq (qAbs_nonneg _) (hg_bd t)) (by decide : QRat.one * QRat.one ≈q QRat.one))
        have hof : (ofReal g t).normSq ≈q g t * g t := by
          unfold ofReal GaussRat.normSq QRat.zero QRat.eqv; let a := g t
          change ((a.num * a.num) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((a.den * a.den : Nat) : Int)) * ((a.den * a.den : Nat) : Int) =
            (a.num * a.num) * (((a.den * a.den) * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hof) hsq
      have hsum := rSum_le_of_le_const (List.range L) ht
      rw [List.length_range] at hsum
      exact QRat.le_of_eqv_right (QRat.le_trans hc (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L) hsum)) (by
        unfold QRat.eqv QRat.ofNat QRat.one
        change ((L : Int) * ((L : Int) * 1)) * 1 = ((L * L : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind)
    exact normSq_sub_le_of_diff_bound hDj_le hQj_le hDQ_diff (by grind)
  -- Step 9: Combine `hdouble_lb` + `∑_{j < M} hcross_j` + `∑_{j < M} 6L * hdft_to_Q` and cancel `M * L ≤ P`!
  refine ⟨w₁, c_neg, β, hw₁_1, hw₁_lt, negMod_lt hPpos c, hβ_lt, ?_⟩
  let Z := rSum (List.range M) (fun j => rSum (List.range P) (fun s => (corr_j j s).normSq))
  let Dsum := rSum (List.range M) (fun j => (dft R.ω P (g₁_j j) (rMax_j j)).normSq)
  let Qsum := rSum (List.range M) (fun j => (Q_j j).normSq)
  have hsum_cr := rSum_le_of_le_const (List.range M) hcross_j
  rw [List.length_range] at hsum_cr
  have hcr_pull : rSum (List.range M) (fun j => QRat.ofNat E * (rSum (List.range P) (fun s => (corr_j j s).normSq) -
        QRat.ofNat (6 * L) * (dft R.ω P (g₁_j j) (rMax_j j)).normSq)) ≈q
      QRat.ofNat E * (Z - QRat.ofNat (6 * L) * Dsum) :=
    QRat.eqv_trans (rSum_mul_left (List.range M) (QRat.ofNat E) _)
      (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_trans (rSum_sub (List.range M) _ _)
        (QRat.eqv_sub_congr (QRat.eqv_refl _) (rSum_mul_left (List.range M) (QRat.ofNat (6 * L)) _))))
  have hcr_tot := QRat.le_of_eqv_left (QRat.eqv_symm hcr_pull) hsum_cr
  have hsum_dq := rSum_le_of_le_const (List.range M) hdft_to_Q
  rw [List.length_range] at hsum_dq
  have hdq_pull : rSum (List.range M) (fun j => QRat.ofNat E * ((dft R.ω P (g₁_j j) (rMax_j j)).normSq - (Q_j j).normSq)) ≈q
      QRat.ofNat E * (Dsum - Qsum) :=
    QRat.eqv_trans (rSum_mul_left (List.range M) (QRat.ofNat E) _)
      (QRat.eqv_mul_congr (QRat.eqv_refl _) (rSum_sub (List.range M) _ _))
  have hdq_tot := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (6 * L)) (QRat.le_of_eqv_left (QRat.eqv_symm hdq_pull) hsum_dq)
  -- `E * (Z - 6 L * Qsum) ≤ M * 32 P^6 5^P + 6 L * M * 4 L² ≤ 64 * M * P^6 * 5^P`!
  have hZQ_err : QRat.ofNat E * (Z - QRat.ofNat (6 * L) * Qsum) ≤ QRat.ofNat (64 * M * P ^ 6 * 5 ^ P) := by
    have hadd := QRat.add_le_add hcr_tot hdq_tot
    have htel : QRat.ofNat E * (Z - QRat.ofNat (6 * L) * Dsum) + QRat.ofNat (6 * L) * (QRat.ofNat E * (Dsum - Qsum)) ≈q
        QRat.ofNat E * (Z - QRat.ofNat (6 * L) * Qsum) := by
      have m1 : QRat.ofNat (6 * L) * (QRat.ofNat E * (Dsum - Qsum)) ≈q QRat.ofNat E * (QRat.ofNat (6 * L) * Dsum - QRat.ofNat (6 * L) * Qsum) := by
        have a1 := QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc_eqv (QRat.ofNat (6 * L)) (QRat.ofNat E) (Dsum - Qsum)))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.mul_comm_eqv _ _) (QRat.eqv_refl _)) (QRat.mul_assoc_eqv _ _ _))
        exact QRat.eqv_trans a1 (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.mul_sub_eqv (QRat.ofNat (6 * L)) Dsum Qsum))
      have hcan : (Z - QRat.ofNat (6 * L) * Dsum) + (QRat.ofNat (6 * L) * Dsum - QRat.ofNat (6 * L) * Qsum) ≈q
          Z - QRat.ofNat (6 * L) * Qsum := by
        let b := QRat.ofNat (6 * L) * Dsum; let c := QRat.ofNat (6 * L) * Qsum; unfold QRat.eqv
        change ((Z.num * (b.den : Int) - b.num * (Z.den : Int)) * ((b.den * c.den : Nat) : Int) +
            (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((Z.den * b.den : Nat) : Int)) * ((Z.den * c.den : Nat) : Int) =
          (Z.num * (c.den : Int) - c.num * (Z.den : Int)) * (((Z.den * b.den) * (b.den * c.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) m1)
        (QRat.eqv_trans (QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat E)
          (Z - QRat.ofNat (6 * L) * Dsum) (QRat.ofNat (6 * L) * Dsum - QRat.ofNat (6 * L) * Qsum)))
          (QRat.eqv_mul_congr (QRat.eqv_refl _) hcan))
    have hL_le_P : L ≤ P := by
      have h1 : 1 ≤ 64 * K_u3 * G := Nat.mul_pos (Nat.mul_pos (by decide) hK_u3) hG_pos
      have h2 := Nat.mul_le_mul_right L h1; dsimp only [G] at h2; omega
    have hrhs_le : QRat.ofNat M * QRat.ofNat (32 * P ^ 6 * 5 ^ P) + QRat.ofNat (6 * L) * (QRat.ofNat M * QRat.ofNat (4 * L * L)) ≤
        QRat.ofNat (64 * M * P ^ 6 * 5 ^ P) := by
      unfold QRat.ofNat
      change (((M : Int) * ((32 * P ^ 6 * 5 ^ P : Nat) : Int)) * ((1 * (1 * 1) : Nat) : Int) +
          (((6 * L : Nat) : Int) * ((M : Int) * ((4 * L * L : Nat) : Int))) * ((1 * 1 : Nat) : Int)) * 1 ≤
        ((64 * M * P ^ 6 * 5 ^ P : Nat) : Int) * (((1 * 1) * (1 * (1 * 1)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have hL3 : 24 * L * L * L ≤ 32 * P ^ 6 * 5 ^ P := by
        have h1 : L * L * L ≤ P * P * P := Nat.mul_le_mul (Nat.mul_le_mul hL_le_P hL_le_P) hL_le_P
        have hp36 : P * P * P ≤ P ^ 6 := by
          have : P * P * P = P ^ 3 := by simp [Nat.pow_succ]
          rw [this]; exact Nat.pow_le_pow_right hPpos (by omega)
        have h5 : 1 ≤ 5 ^ P := Nat.one_le_pow P 5 (by omega)
        have hm := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 24 ≤ 32) (Nat.le_trans h1 hp36)) h5; grind
      have hM_L3 := Nat.mul_le_mul_left M hL3
      have hM_L3_i := Int.ofNat_le.mpr hM_L3; simp only [Int.natCast_mul] at hM_L3_i; grind
    exact QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_symm htel) hadd) hrhs_le
  -- Combine `hdouble_lb` (`L * P² ≤ 64 * K_u3 * G * M * Z`) and `hZQ_err` (`E * (Z - 6 L Qsum) ≤ 64 M P^6 5^P`)!
  -- Notice `64 * K_u3 * G * M * (64 M P^6 5^P) * 4 ≤ E * (L * P²)` because `M ≤ P` ⇒ `M² P^6 ≤ P^8 ≤ L * P^8`!
  have herr_kill : 16384 * K_u3 * G * (M * M) * P ^ 6 * 5 ^ P ≤ E * (L * P * P) := by
    have hMleP : M ≤ P := Nat.div_le_self P L
    have hM2 : M * M ≤ P * P := Nat.mul_le_mul hMleP hMleP
    have hK4 : K_u3 ≤ K_u3 ^ 4 := by
      calc K_u3 = K_u3 ^ 1 := (Nat.pow_one K_u3).symm
        _ ≤ K_u3 ^ 4 := Nat.pow_le_pow_right hK_u3 (by decide)
    have h1 : 16384 * K_u3 * G * (M * M) * P ^ 6 * 5 ^ P ≤ 2 ^ 20 * P ^ 9 * 5 ^ P * K_u3 ^ 4 * G := by
      have hp89 : (M * M) * P ^ 6 ≤ P ^ 9 := by
        have h8 : (P * P) * P ^ 6 = P ^ 8 := by
          have : P * P = P ^ 2 := by simp [Nat.pow_succ]
          rw [this, ← Nat.pow_add]
        have ha := Nat.mul_le_mul_right (P ^ 6) hM2
        rw [h8] at ha
        exact Nat.le_trans ha (Nat.pow_le_pow_right hPpos (by omega))
      have hb := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 16384 ≤ 2 ^ 20) hp89)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (5 ^ P)) hK4) (Nat.le_refl G))
      grind
    have h2 : 2 ^ 20 * P ^ 9 * 5 ^ P * K_u3 ^ 4 * G ≤ E * (L * P * P) :=
      Nat.le_trans hE (Nat.le_mul_of_pos_right E (Nat.mul_pos (Nat.mul_pos hL_pos hPpos) hPpos))
    exact Nat.le_trans h1 h2
  -- Wait: `64 * K_u3 * G * M * (6 L * Qsum) = 384 * K_u3 * G * (M * L) * Qsum ≤ 384 * K_u3 * G * P * Qsum`!
  -- With factor `(3/4)` from error subtraction: `(3/4) L P² ≤ 384 K_u3 G P Qsum` ⇒ `L P ≤ 512 K_u3 G Qsum`!
  -- CHECK THAT ARITHMETIC: `4 * 384 = 1536 = 3 * 512`!! EXACT!!
  change ((L * P * P : Nat) : Int) * ((1 * Z.den : Nat) : Int) ≤ (((64 * K_u3 * G * M : Nat) : Int) * Z.num) * 1 at hdouble_lb
  change ((E : Int) * (Z.num * ((1 * Qsum.den : Nat) : Int) - (((6 * L : Nat) : Int) * Qsum.num) * (Z.den : Int))) * 1 ≤
    ((64 * M * P ^ 6 * 5 ^ P : Nat) : Int) * ((1 * (Z.den * (1 * Qsum.den)) : Nat) : Int) at hZQ_err
  change ((L * P : Nat) : Int) * ((1 * Qsum.den : Nat) : Int) ≤ (((512 * K_u3 * G : Nat) : Int) * Qsum.num) * 1
  have hZd := QRat.den_int_pos Z; have hQd := QRat.den_int_pos Qsum
  have hEint : (0 : Int) < (E : Int) := by omega
  have hPint : (0 : Int) < (P : Int) := by omega
  have hML_i : (M : Int) * (L : Int) ≤ (P : Int) := by
    have := Int.ofNat_le.mpr hML_le; simp only [Int.natCast_mul] at this; exact this
  have hQ_nn : (0 : Int) ≤ Qsum.num := by
    have hnn : QRat.zero ≤ Qsum := rSum_nonneg (List.range M) fun j _ => GaussRat.normSq_nonneg (Q_j j)
    change (0 : Int) * (Qsum.den : Int) ≤ Qsum.num * 1 at hnn; omega
  have herr_i : (16384 * (K_u3 : Int) * (G : Int) * ((M : Int) * (M : Int)) * ((P ^ 6 : Nat) : Int) * ((5 ^ P : Nat) : Int)) ≤
      (E : Int) * ((L : Int) * (P : Int) * (P : Int)) := by
    have := Int.ofNat_le.mpr herr_kill; simp only [Int.natCast_mul] at this; grind
  simp only [Int.natCast_mul, Int.natCast_one] at hdouble_lb hZQ_err ⊢
  have hnn256 : (0 : Int) ≤ 256 * (K_u3 : Int) * (G : Int) * (M : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg K_u3)) (Int.natCast_nonneg G)) (Int.natCast_nonneg M)
  have hnn1536 : (0 : Int) ≤ 1536 * (K_u3 : Int) * (G : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg K_u3)) (Int.natCast_nonneg G)
  have hm1 := Int.mul_le_mul_of_nonneg_left hZQ_err hnn256
  have hm2 := Int.mul_le_mul_of_nonneg_left hdouble_lb (Int.mul_nonneg (Int.le_of_lt hEint) (Int.mul_nonneg (by omega : (0 : Int) ≤ 4) (Int.le_of_lt hQd)))
  have hm3 := Int.mul_le_mul_of_nonneg_right herr_i (Int.mul_nonneg (Int.le_of_lt hZd) (Int.le_of_lt hQd))
  -- `3 * E * L * P² * Z.den * Qsum.den ≤ 4 * 384 * E * K_u3 * G * (M * L) * Qsum.num * Z.den`
  -- `≤ 1536 * E * K_u3 * G * P * Qsum.num * Z.den = 3 * E * P * (512 * K_u3 * G * Qsum.num) * Z.den`!
  have hML_step := Int.mul_le_mul_of_nonneg_right hML_i
    (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hEint) hnn1536)
      (Int.mul_nonneg hQ_nn (Int.le_of_lt hZd)))
  have hstep : (3 * (E : Int) * (P : Int)) * (((L : Int) * (P : Int)) * (Qsum.den : Int)) * (Z.den : Int) ≤
      (3 * (E : Int) * (P : Int)) * ((512 * (K_u3 : Int) * (G : Int)) * Qsum.num) * (Z.den : Int) := by grind
  have hstep2 := Int.le_of_mul_le_mul_right hstep hZd
  have hres := Int.le_of_mul_le_mul_left hstep2 (Int.mul_pos (Int.mul_pos (by omega) hEint) hPint); grind

end Wave8Crowns.GowersU3InverseZ
