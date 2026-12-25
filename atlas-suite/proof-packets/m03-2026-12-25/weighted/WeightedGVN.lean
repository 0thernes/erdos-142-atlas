/- Adaptation of the pinned Wave8Crowns GVN proof, Alexander Stephen Donahue,
Apache-2.0. The reindexing proof is retained verbatim; exact Cauchy-Schwarz
weights replace unit-count bounds. -/
import Wave8Crowns.Gowers1998R4Z
namespace M03.Weighted
open Wave8Crowns Wave8Crowns.AdditiveCore Wave8Crowns.BertrandPrimes
open Wave8Crowns.RationalFourier Wave8Crowns.RationalDFT Wave8Crowns.BohrSets
open Wave8Crowns.FourierHelpers Wave8Crowns.BSGAndRuzsaModel
open Wave8Crowns.GowersU3InverseZ Wave8Crowns.Gowers1998R4Z
private theorem add_mod_add_eq (P a b c : Nat) : ((a + b) % P + c) % P = (a + b + c) % P := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

-- Flatten the rectangular domain and use the original exact-rational full CS.
private theorem cs2 (P : Nat) (a b : Nat → Nat → QRat) :
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => a i j * b i j)) *
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => a i j * b i j)) ≤
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => a i j * a i j)) *
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => b i j * b i j)) := by
  let l := (List.range P).flatMap (fun i => (List.range P).map (fun j => (i,j)))
  have h (f : Nat → Nat → QRat) : rSum l (fun x => f x.1 x.2) ≈q
      rSum (List.range P) (fun i => rSum (List.range P) (fun j => f i j)) := by
    apply QRat.eqv_trans (Wave8Crowns.Gowers1998R4Z.rSum_flatMap _ _ _)
    apply rSum_eqv_congr; intro i _
    rw [rSum_map]
    exact QRat.eqv_refl _
  have cs := rSum_cauchy_schwarz_gen l (fun x => a x.1 x.2) (fun x => b x.1 x.2)
  exact QRat.le_of_eqv_right (QRat.le_of_eqv_left
    (QRat.eqv_symm (QRat.eqv_mul_congr (h (fun i j => a i j*b i j)) (h (fun i j => a i j*b i j)))) cs)
    (QRat.eqv_mul_congr (h (fun i j => a i j*a i j)) (h (fun i j => b i j*b i j)))

private theorem cs3 (P : Nat) (a b : Nat → Nat → Nat → QRat) :
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => a i j k * b i j k))) *
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => a i j k * b i j k))) ≤
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => a i j k * a i j k))) *
    rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => b i j k * b i j k))) := by
  let l := (List.range P).flatMap (fun i => (List.range P).flatMap (fun j => (List.range P).map (fun k => (i,j,k))))
  have h (f : Nat → Nat → Nat → QRat) : rSum l (fun x => f x.1 x.2.1 x.2.2) ≈q
      rSum (List.range P) (fun i => rSum (List.range P) (fun j => rSum (List.range P) (fun k => f i j k))) := by
    apply QRat.eqv_trans (Wave8Crowns.Gowers1998R4Z.rSum_flatMap _ _ _)
    apply rSum_eqv_congr; intro i _
    apply QRat.eqv_trans (Wave8Crowns.Gowers1998R4Z.rSum_flatMap _ _ _)
    apply rSum_eqv_congr; intro j _
    rw [rSum_map]
    exact QRat.eqv_refl _
  have cs := rSum_cauchy_schwarz_gen l (fun x => a x.1 x.2.1 x.2.2) (fun x => b x.1 x.2.1 x.2.2)
  exact QRat.le_of_eqv_right (QRat.le_of_eqv_left
    (QRat.eqv_symm (QRat.eqv_mul_congr (h (fun i j k => a i j k*b i j k)) (h (fun i j k => a i j k*b i j k)))) cs)
    (QRat.eqv_mul_congr (h (fun i j k => a i j k*a i j k)) (h (fun i j k => b i j k*b i j k)))

def W0 (P : Nat) (g : Nat → QRat) := rSum (List.range P) (fun x => g x*g x)
def W1 (P t : Nat) (g : Nat → QRat) :=
  rSum (List.range P) (fun h => rSum (List.range P) (fun x => diffFunc P (t*h) g x * diffFunc P (t*h) g x))
def W2 (P t u : Nat) (g : Nat → QRat) :=
  rSum (List.range P) (fun h => rSum (List.range P) (fun k => rSum (List.range P) (fun x =>
    diffFunc P (u*k) (diffFunc P (t*h) g) x * diffFunc P (u*k) (diffFunc P (t*h) g) x)))

theorem w0_nonneg (P : Nat) (g : Nat→QRat) : QRat.zero ≤ W0 P g := by
  exact rSum_nonneg _ (fun x _ => QRat.sq_nonneg _)
theorem w1_nonneg (P t : Nat) (g : Nat→QRat) : QRat.zero ≤ W1 P t g := by
  exact rSum_nonneg _ (fun h _ => rSum_nonneg _ (fun x _ => QRat.sq_nonneg _))

private theorem collect_sq (a b : QRat) : (a*b)*(a*b) ≈q (a*a)*(b*b) := by
  unfold QRat.eqv
  change ((a.num*b.num)*(a.num*b.num))*((((a.den*a.den)*(b.den*b.den)):Nat):Int) =
    ((a.num*a.num)*(b.num*b.num))*((((a.den*b.den)*(a.den*b.den)):Nat):Int)
  simp only [Int.natCast_mul]; grind
theorem weighted_gvn {P s₀ s₁ s₂ s₃ : Nat} (hP : IsPrimeNat P)
    (hs₀ : s₀ < P) (hs₁ : s₁ < P) (hs₂ : s₂ < P) (hs₃ : s₃ < P)
    (_h01 : s₀ ≠ s₁) (_h02 : s₀ ≠ s₂) (h03 : s₀ ≠ s₃)
    (_h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (g₀ g₁ g₂ g₃ : Nat → QRat)
    (_hg₀ : ∀ x, x < P → qAbs (g₀ x) ≤ QRat.one)
    (_hg₁ : ∀ x, x < P → qAbs (g₁ x) ≤ QRat.one)
    (_hg₂ : ∀ x, x < P → qAbs (g₂ x) ≤ QRat.one)
    (_hg₃ : ∀ x, x < P → qAbs (g₃ x) ≤ QRat.one) :
    let F := slopeForm P s₀ s₁ s₂ s₃ g₀ g₁ g₂ g₃
    let F2 := F * F
    let F4 := F2 * F2
    let A := W0 P g₀
    let B := W1 P (subMod P s₁ s₀) g₁
    let C := W2 P (subMod P s₂ s₀) (subMod P s₂ s₁) g₂
    let K := (A*A)*B
    F4 * F4 ≤ ((K*K)*C) * (QRat.ofNat P * U3Raw P g₃) := by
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
  let A := W0 P g₀
  let B := W1 P t₁ g₁
  let C := W2 P t₂ u₂ g₂
  let K := (A*A)*B
  have hA := w0_nonneg P g₀
  have hB := w1_nonneg P t₁ g₁
  have hCS1 : F * F ≤ A * rSum (List.range P) (fun y => B₁ y * B₁ y) := by
    have hc := rSum_cauchy_schwarz_gen (List.range P) g₀ B₁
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
  have hCS2 : (F*F)*(F*F) ≤ K *
      rSum (List.range P) (fun h1 => rSum (List.range P) (fun z => C₁ h1 z*C₁ h1 z)) := by
    have h1 := qrat_sq_le_sq (QRat.sq_nonneg F) (QRat.le_of_eqv_right hCS1 (QRat.eqv_mul_congr (QRat.eqv_refl _) hB1_eq))
    let S := rSum (List.range P) (fun h1 => rSum (List.range P) (fun z => diffFunc P (t₁*h1) g₁ z*C₁ h1 z))
    have hc := cs2 P (fun h1 z => diffFunc P (t₁*h1) g₁ z) C₁
    have hm := QRat.mul_le_mul_of_nonneg_left (QRat.sq_nonneg A) hc
    exact QRat.le_trans (QRat.le_of_eqv_right h1 (collect_sq A S))
      (QRat.le_of_eqv_right hm (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _)))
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
  have hCS3 : ((F*F)*(F*F))*((F*F)*(F*F)) ≤ ((K*K)*C) *
      rSum (List.range P) (fun h1 => rSum (List.range P) (fun h2 => rSum (List.range P) (fun w =>
        D₂ h1 h2 w*D₂ h1 h2 w))) := by
    have h1 := qrat_sq_le_sq (QRat.sq_nonneg (F*F)) (QRat.le_of_eqv_right hCS2 (QRat.eqv_mul_congr (QRat.eqv_refl _) hC1_eq))
    let S := rSum (List.range P) (fun h1 => rSum (List.range P) (fun h2 => rSum (List.range P) (fun w =>
      diffFunc P (u₂*h2) (diffFunc P (t₂*h1) g₂) w*D₂ h1 h2 w)))
    have hc := cs3 P (fun h1 h2 w => diffFunc P (u₂*h2) (diffFunc P (t₂*h1) g₂) w) D₂
    have hm := QRat.mul_le_mul_of_nonneg_left (QRat.sq_nonneg K) hc
    exact QRat.le_trans (QRat.le_of_eqv_right h1 (collect_sq K S))
      (QRat.le_of_eqv_right hm (QRat.eqv_symm (QRat.mul_assoc_eqv _ _ _)))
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
  exact QRat.le_of_eqv_right hCS3 (QRat.eqv_mul_congr (QRat.eqv_refl _) hD2_eq)

#print axioms weighted_gvn
end M03.Weighted
