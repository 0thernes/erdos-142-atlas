/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-8 Sovereign Crowns — Pillar 1B (`Wave8Crowns/BSGAndRuzsaModel.lean`):
Exact zero-Mathlib `ℤ²` additive-energy lift, Balog–Szemerédi–Gowers + Petridis–Plünnecke–Ruzsa
`|6Γ₀ - 6Γ₀|` doubling bound, Ruzsa 6-modeling into `ℤ/qℤ`, exact-rational Bogolyubov
`B(Λ, q/64) ⊆ 2A' - 2A'`, multidimensional Dirichlet progression extraction, 6-isomorphism
step-induction, and graph-invertibility extraction of a dense 1D linear piece of the phase
function `φ : H → ℤ/Pℤ` with nonzero step `1 ≤ w₁ < P` — ZERO Mathlib, ZERO `Real`,
ZERO `Complex`, ZERO Minkowski/John/GAP machinery.
-/
import Wave8Crowns.AdditiveCore
import Wave8Crowns.BertrandPrimes
import Wave8Crowns.FourierHelpers

namespace Wave8Crowns.BSGAndRuzsaModel

open Wave8Crowns
open Wave8Crowns.AdditiveCore
open Wave8Crowns.BertrandPrimes
open Wave8Crowns.RationalFourier
open Wave8Crowns.RationalDFT
open Wave8Crowns.BohrSets
open Wave8Crowns.FourierHelpers

/-! ### Section 1: `AbGroup (Int × Int)` & Lifting Mod-`P` Phase-Graph Energy to `ℤ²` -/

instance instAbGroupIntProd : AbGroup (Int × Int) where
  zero := (0, 0)
  add p q := (p.1 + q.1, p.2 + q.2)
  neg p := (-p.1, -p.2)
  add_assoc a b c := Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  add_comm a b := Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
  zero_add a := Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  add_neg_cancel a := Prod.ext (Int.add_right_neg a.1) (Int.add_right_neg a.2)

/-- Mod-`P` additive energy of the phase graph `{(h, φ h) : h ∈ H} ⊆ (ℤ/Pℤ)²`. -/
def modEnergy (P : Nat) (H : FSet Nat) (φ : Nat → Nat) : Nat :=
  (FSet.filter
    (fun q : (Nat × Nat) × (Nat × Nat) =>
      decide ((q.1.1 + q.1.2) % P = (q.2.1 + q.2.2) % P ∧
              (φ q.1.1 + φ q.1.2) % P = (φ q.2.1 + φ q.2.2) % P))
    (FSet.prod (FSet.prod H H) (FSet.prod H H))).card

/-- Lift of the phase graph `{(h, φ h) : h ∈ H}` into `ℤ²`. -/
def graphLift (H : FSet Nat) (φ : Nat → Nat) : FSet (Int × Int) :=
  FSet.image (fun (h : Nat) => ((h : Int), (φ h : Int))) H

theorem card_graphLift (H : FSet Nat) (φ : Nat → Nat) :
    (graphLift H φ).card = H.card := by
  unfold graphLift
  have h1 : (FSet.image (fun (h : Nat) => ((h : Int), (φ h : Int))) H).card ≤ H.card :=
    FSet.card_image_le _ H
  have h2 : H.card ≤ (FSet.image (fun (h : Nat) => ((h : Int), (φ h : Int))) H).card := by
    apply FSet.card_le_of_inj (fun (h : Nat) => ((h : Int), (φ h : Int)))
    · intro h hh; exact FSet.mem_image.mpr ⟨h, hh, rfl⟩
    · intro h₁ h₂ _ _ heq
      have hf : (h₁ : Int) = (h₂ : Int) := congrArg Prod.fst heq
      exact Int.ofNat.inj hf
  omega

/-- Exact 4-term Cauchy–Schwarz: `(a + b + c + d)² ≤ 4 (a² + b² + c² + d²)`. -/
private theorem cs4_nat (a b c d : Nat) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have hi : ((a + b + c + d : Int)) ^ 2 ≤ 4 * ((a : Int) ^ 2 + (b : Int) ^ 2 + (c : Int) ^ 2 + (d : Int) ^ 2) := by
    have hdiff : 4 * ((a : Int) ^ 2 + (b : Int) ^ 2 + (c : Int) ^ 2 + (d : Int) ^ 2) - ((a + b + c + d : Int)) ^ 2 =
        ((a : Int) - b) ^ 2 + ((a : Int) - c) ^ 2 + ((a : Int) - d) ^ 2 +
        ((b : Int) - c) ^ 2 + ((b : Int) - d) ^ 2 + ((c : Int) - d) ^ 2 := by grind
    have hsq : ∀ z : Int, 0 ≤ z ^ 2 := fun z => by
      have : z ^ 2 = z * z := by simp [Int.pow_succ]
      rw [this]
      by_cases hz : 0 ≤ z
      · exact Int.mul_nonneg hz hz
      · have h := Int.mul_nonneg (by omega : 0 ≤ -z) (by omega : 0 ≤ -z); grind
    have hnn := Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
      (hsq ((a : Int) - b)) (hsq ((a : Int) - c))) (hsq ((a : Int) - d)))
      (hsq ((b : Int) - c))) (hsq ((b : Int) - d))) (hsq ((c : Int) - d))
    omega
  have hcast : (((a + b + c + d) ^ 2 : Nat) : Int) ≤ ((4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) : Nat) : Int) := by
    simp only [Int.natCast_pow, Int.natCast_mul, Int.natCast_add]; exact hi
  exact Int.ofNat_le.mp hcast

/-- Exact `ℤ²` energy lift: if `H ⊆ [0, P)` and `φ(H) ⊆ [0, P)`, then
    `modEnergy P H φ ≤ 4 * addEnergy (graphLift H φ) (graphLift H φ)`. -/
theorem modEnergy_le_four_mul_addEnergy_graphLift {P : Nat} (hP : 0 < P)
    (H : FSet Nat) (φ : Nat → Nat)
    (hH : ∀ h, h ∈ H → h < P) (hφ : ∀ h, h ∈ H → φ h < P) :
    modEnergy P H φ ≤ 4 * addEnergy (graphLift H φ) (graphLift H φ) := by
  let Γ := graphLift H φ
  let modSum : Nat × Nat → Nat × Nat := fun p => ((p.1 + p.2) % P, (φ p.1 + φ p.2) % P)
  let MSet : FSet (Nat × Nat) := FSet.image modSum (FSet.prod H H)
  let cMod : Nat × Nat → Nat := fun s =>
    (FSet.filter (fun p => decide (modSum p = s)) (FSet.prod H H)).card
  -- Step 1: `modEnergy P H φ = MSet.sum (fun s => cMod s ^ 2)`.
  have hmod_eq : modEnergy P H φ = MSet.sum (fun s => cMod s ^ 2) := by
    have hfib : MSet.sum (fun s => cMod s ^ 2) =
        MSet.sum (fun s => (FSet.filter (fun q : (Nat × Nat) × (Nat × Nat) =>
          decide (modSum q.1 = s ∧ modSum q.2 = s)) (FSet.prod (FSet.prod H H) (FSet.prod H H))).card) := by
      apply FSet.sum_congr; intro s _
      let F := FSet.filter (fun p => decide (modSum p = s)) (FSet.prod H H)
      have hsq : cMod s ^ 2 = (FSet.prod F F).card := by
        rw [FSet.card_prod]; simp [cMod, F, Nat.pow_succ]
      rw [hsq]
      apply FSet.card_eq_card_of_equiv; intro ⟨p₁, p₂⟩
      simp only [FSet.mem_prod, FSet.mem_filter, F, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hp₁, hs₁⟩, ⟨hp₂, hs₂⟩⟩; exact ⟨⟨hp₁, hp₂⟩, ⟨hs₁, hs₂⟩⟩
      · rintro ⟨⟨hp₁, hp₂⟩, ⟨hs₁, hs₂⟩⟩; exact ⟨⟨hp₁, hs₁⟩, ⟨hp₂, hs₂⟩⟩
    rw [hfib]
    have hswap : MSet.sum (fun s => (FSet.filter (fun q : (Nat × Nat) × (Nat × Nat) =>
        decide (modSum q.1 = s ∧ modSum q.2 = s)) (FSet.prod (FSet.prod H H) (FSet.prod H H))).card) =
        (FSet.prod (FSet.prod H H) (FSet.prod H H)).sum (fun q =>
          MSet.sum (fun s => if decide (modSum q.1 = s ∧ modSum q.2 = s) then 1 else 0)) := by
      rw [FSet.sum_congr (fun s _ => (FSet.sum_indicator_eq_card_filter _ _).symm), FSet.sum_comm]
    rw [hswap]
    have hpt : ∀ q, q ∈ FSet.prod (FSet.prod H H) (FSet.prod H H) →
        MSet.sum (fun s => if decide (modSum q.1 = s ∧ modSum q.2 = s) then 1 else 0) =
        if decide ((q.1.1 + q.1.2) % P = (q.2.1 + q.2.2) % P ∧
                   (φ q.1.1 + φ q.1.2) % P = (φ q.2.1 + φ q.2.2) % P) then 1 else 0 := by
      intro ⟨p₁, p₂⟩ hq
      have hp₁ : p₁ ∈ FSet.prod H H := (FSet.mem_prod.mp hq).1
      rw [FSet.sum_indicator_eq_card_filter]
      by_cases heq : modSum p₁ = modSum p₂
      · have hpair : (p₁.1 + p₁.2) % P = (p₂.1 + p₂.2) % P ∧ (φ p₁.1 + φ p₁.2) % P = (φ p₂.1 + φ p₂.2) % P :=
          ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        simp only [decide_eq_true hpair, ↓reduceIte]
        have hm1 : modSum p₁ ∈ MSet := FSet.mem_image.mpr ⟨p₁, hp₁, rfl⟩
        have hsing : (FSet.filter (fun s => decide (modSum p₁ = s ∧ modSum p₂ = s)) MSet).card =
            (FSet.singleton (modSum p₁)).card :=
          FSet.card_eq_card_of_equiv fun s => by
            rw [FSet.mem_filter, FSet.mem_singleton]
            simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨_, h1, _⟩; exact h1.symm
            · rintro rfl; exact ⟨hm1, rfl, heq.symm⟩
        rw [hsing, FSet.card_singleton]
      · have hnpair : ¬((p₁.1 + p₁.2) % P = (p₂.1 + p₂.2) % P ∧ (φ p₁.1 + φ p₁.2) % P = (φ p₂.1 + φ p₂.2) % P) := by
          intro hp; exact heq (Prod.ext hp.1 hp.2)
        simp only [decide_eq_false hnpair, Bool.false_eq_true, ↓reduceIte]
        cases hfl : (FSet.filter (fun s => decide (modSum p₁ = s ∧ modSum p₂ = s)) MSet).elems with
        | nil => unfold FSet.card; rw [hfl]; rfl
        | cons s _ =>
          exfalso
          have hs : s ∈ FSet.filter (fun s => decide (modSum p₁ = s ∧ modSum p₂ = s)) MSet := by
            change s ∈ (FSet.filter _ MSet).elems; rw [hfl]; exact List.mem_cons_self ..
          have hcond : modSum p₁ = s ∧ modSum p₂ = s := by simpa using (FSet.mem_filter.mp hs).2
          exact heq (hcond.1.trans hcond.2.symm)
    rw [FSet.sum_congr hpt, FSet.sum_indicator_eq_card_filter]; rfl
  -- Step 2: For each `s = (s₁, s₂) ∈ MSet`, `cMod s` splits into the 4 `ℤ²` carries `(0,0),(0,1),(1,0),(1,1)`!
  let liftPt : Nat → Nat → Nat × Nat → Int × Int := fun c₁ c₂ s =>
    ((s.1 : Int) + (c₁ : Int) * (P : Int), (s.2 : Int) + (c₂ : Int) * (P : Int))
  have hsplit_s : ∀ s, s ∈ MSet →
      cMod s ≤ repCount Γ Γ (liftPt 0 0 s) + repCount Γ Γ (liftPt 0 1 s) +
               repCount Γ Γ (liftPt 1 0 s) + repCount Γ Γ (liftPt 1 1 s) := by
    intro s _
    let F := FSet.filter (fun p => decide (modSum p = s)) (FSet.prod H H)
    let part : Nat → Nat → FSet (Nat × Nat) := fun c₁ c₂ =>
      FSet.filter (fun p => decide ((p.1 + p.2) / P = c₁ ∧ (φ p.1 + φ p.2) / P = c₂)) F
    have hcov : F.card ≤ (part 0 0).card + (part 0 1).card + (part 1 0).card + (part 1 1).card := by
      have h1 : F.card = F.sum (fun _ => 1) := by rw [FSet.sum_const, Nat.mul_one]
      have hp_eq : ∀ c₁ c₂, (part c₁ c₂).card =
          F.sum (fun p => if decide ((p.1 + p.2) / P = c₁ ∧ (φ p.1 + φ p.2) / P = c₂) then 1 else 0) :=
        fun c₁ c₂ => (FSet.sum_indicator_eq_card_filter F _).symm
      rw [h1, hp_eq 0 0, hp_eq 0 1, hp_eq 1 0, hp_eq 1 1]
      rw [← FSet.sum_add, ← FSet.sum_add, ← FSet.sum_add]
      apply FSet.sum_le_sum; intro ⟨h₁, h₂⟩ hp
      have hmem := (FSet.mem_filter.mp hp).1
      have hh₁ : h₁ < P := hH h₁ (FSet.mem_prod.mp hmem).1
      have hh₂ : h₂ < P := hH h₂ (FSet.mem_prod.mp hmem).2
      have hφ₁ : φ h₁ < P := hφ h₁ (FSet.mem_prod.mp hmem).1
      have hφ₂ : φ h₂ < P := hφ h₂ (FSet.mem_prod.mp hmem).2
      have hq1 : (h₁ + h₂) / P < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hq2 : (φ h₁ + φ h₂) / P < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hcases : ((h₁ + h₂) / P = 0 ∨ (h₁ + h₂) / P = 1) ∧
                    ((φ h₁ + φ h₂) / P = 0 ∨ (φ h₁ + φ h₂) / P = 1) :=
        ⟨by cases hq1v : (h₁ + h₂) / P with
            | zero => left; rfl
            | succ k => right; rw [hq1v] at hq1; omega,
         by cases hq2v : (φ h₁ + φ h₂) / P with
            | zero => left; rfl
            | succ k => right; rw [hq2v] at hq2; omega⟩
      rcases hcases with ⟨h1c | h1c, h2c | h2c⟩ <;> simp [h1c, h2c]
    have hle_rep : ∀ c₁ c₂, (part c₁ c₂).card ≤ repCount Γ Γ (liftPt c₁ c₂ s) := by
      intro c₁ c₂
      unfold repCount
      apply FSet.card_le_of_inj (fun p : Nat × Nat => (((p.1 : Int), (φ p.1 : Int)), ((p.2 : Int), (φ p.2 : Int))))
      · intro ⟨h₁, h₂⟩ hp
        rcases FSet.mem_filter.mp hp with ⟨hpF, hdiv_b⟩
        rcases FSet.mem_filter.mp hpF with ⟨hpHH, hmod_b⟩
        rcases FSet.mem_prod.mp hpHH with ⟨hh₁, hh₂⟩
        have hmod : modSum (h₁, h₂) = s := by simpa using hmod_b
        have hdiv : (h₁ + h₂) / P = c₁ ∧ (φ h₁ + φ h₂) / P = c₂ := by simpa using hdiv_b
        rw [FSet.mem_filter, FSet.mem_prod]
        refine ⟨⟨FSet.mem_image.mpr ⟨h₁, hh₁, rfl⟩, FSet.mem_image.mpr ⟨h₂, hh₂, rfl⟩⟩, ?_⟩
        simp only [decide_eq_true_eq]
        apply Prod.ext
        · change (h₁ : Int) + (h₂ : Int) = (s.1 : Int) + (c₁ : Int) * (P : Int)
          have hd := Nat.div_add_mod (h₁ + h₂) P
          have hs1 : (h₁ + h₂) % P = s.1 := congrArg Prod.fst hmod
          rw [hdiv.1, hs1] at hd
          have hcast : ((P * c₁ + s.1 : Nat) : Int) = ((h₁ + h₂ : Nat) : Int) := congrArg Nat.cast hd
          simp only [Int.natCast_add, Int.natCast_mul] at hcast; grind
        · change (φ h₁ : Int) + (φ h₂ : Int) = (s.2 : Int) + (c₂ : Int) * (P : Int)
          have hd := Nat.div_add_mod (φ h₁ + φ h₂) P
          have hs2 : (φ h₁ + φ h₂) % P = s.2 := congrArg Prod.snd hmod
          rw [hdiv.2, hs2] at hd
          have hcast : ((P * c₂ + s.2 : Nat) : Int) = ((φ h₁ + φ h₂ : Nat) : Int) := congrArg Nat.cast hd
          simp only [Int.natCast_add, Int.natCast_mul] at hcast; grind
      · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ _ _ heq
        have h1 : (a₁ : Int) = (a₂ : Int) := congrArg (fun z => z.1.1) heq
        have h2 : (b₁ : Int) = (b₂ : Int) := congrArg (fun z => z.2.1) heq
        exact Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2)
    have h00 := hle_rep 0 0; have h01 := hle_rep 0 1
    have h10 := hle_rep 1 0; have h11 := hle_rep 1 1
    exact Nat.le_trans hcov (by omega)
  -- Step 3: Square via `cs4_nat` and sum over `s ∈ MSet`; all `(c₁, c₂, s)` yield DISTINCT `liftPt c₁ c₂ s ∈ ℤ²`!
  rw [hmod_eq]
  have hsum4 : MSet.sum (fun s => cMod s ^ 2) ≤
      4 * MSet.sum (fun s => repCount Γ Γ (liftPt 0 0 s) ^ 2 + repCount Γ Γ (liftPt 0 1 s) ^ 2 +
                             repCount Γ Γ (liftPt 1 0 s) ^ 2 + repCount Γ Γ (liftPt 1 1 s) ^ 2) := by
    rw [← FSet.sum_mul_left]
    apply FSet.sum_le_sum; intro s hs
    have hle := hsplit_s s hs
    have hsq : cMod s ^ 2 ≤ (repCount Γ Γ (liftPt 0 0 s) + repCount Γ Γ (liftPt 0 1 s) +
                             repCount Γ Γ (liftPt 1 0 s) + repCount Γ Γ (liftPt 1 1 s)) ^ 2 :=
      Nat.mul_le_mul hle hle |> fun h => by simpa [Nat.pow_succ] using h
    exact Nat.le_trans hsq (cs4_nat ..)
  have hsum_le_addEnergy :
      MSet.sum (fun s => repCount Γ Γ (liftPt 0 0 s) ^ 2 + repCount Γ Γ (liftPt 0 1 s) ^ 2 +
                         repCount Γ Γ (liftPt 1 0 s) ^ 2 + repCount Γ Γ (liftPt 1 1 s) ^ 2) ≤
      addEnergy Γ Γ := by
    let C4 : FSet (Nat × Nat) := FSet.ofList [(0, 0), (0, 1), (1, 0), (1, 1)]
    let P4 := FSet.prod MSet C4
    have hP4_sum : MSet.sum (fun s => repCount Γ Γ (liftPt 0 0 s) ^ 2 + repCount Γ Γ (liftPt 0 1 s) ^ 2 +
        repCount Γ Γ (liftPt 1 0 s) ^ 2 + repCount Γ Γ (liftPt 1 1 s) ^ 2) =
        P4.sum (fun p => repCount Γ Γ (liftPt p.2.1 p.2.2 p.1) ^ 2) := by
      have hprod_sum : ∀ (A : FSet (Nat × Nat)) (B : FSet (Nat × Nat)) (f : (Nat × Nat) × (Nat × Nat) → Nat),
          (FSet.prod A B).sum f = A.sum (fun a => B.sum (fun b => f (a, b))) := by
        intro A B f
        have h1 : ∀ l : List (Nat × Nat), l.Nodup →
            (FSet.ofList (l.flatMap (fun a => B.elems.map (fun b => (a, b))))).sum f =
            (l.map (fun a => B.sum (fun b => f (a, b)))).sum := by
          intro l hnd
          induction l with
          | nil => rfl
          | cons a t ih =>
            have hcons := List.nodup_cons.mp hnd
            have hnd_all : ((a :: t).flatMap (fun x => B.elems.map (fun b => (x, b)))).Nodup := by
              have haux : ∀ m : List (Nat × Nat), m.Nodup →
                  (m.flatMap (fun x => B.elems.map (fun b => (x, b)))).Nodup := by
                intro m hm; induction m with
                | nil => simp
                | cons u us ihu =>
                  have hcu := List.nodup_cons.mp hm
                  simp only [List.flatMap_cons, List.nodup_append]
                  refine ⟨?_, ihu hcu.2, ?_⟩
                  · have : ∀ lb : List (Nat × Nat), lb.Nodup → (lb.map (fun b => (u, b))).Nodup := by
                      intro lb hlb; induction lb with
                      | nil => simp
                      | cons v vs ihv =>
                        have hcv := List.nodup_cons.mp hlb
                        simp only [List.map_cons, List.nodup_cons]
                        refine ⟨fun hm => ?_, ihv hcv.2⟩
                        rw [List.mem_map] at hm; obtain ⟨w, hw, heq⟩ := hm
                        exact hcv.1 ((Prod.mk.inj heq).2 ▸ hw)
                    exact this B.elems B.nodup
                  · intro p hp1 q' hq2 heq
                    subst heq
                    rw [List.mem_map] at hp1; obtain ⟨b, _, rfl⟩ := hp1
                    rw [List.mem_flatMap] at hq2; obtain ⟨v, hv, hmv⟩ := hq2
                    rw [List.mem_map] at hmv; obtain ⟨_, _, heq⟩ := hmv
                    exact hcu.1 ((Prod.mk.inj heq).1 ▸ hv)
              exact haux (a :: t) hnd
            have hdedup_eq : ∀ l0 : List ((Nat × Nat) × (Nat × Nat)), l0.Nodup →
                (FSet.ofList l0).elems = l0 := by
              intro l0 hl0; change dedup l0 = l0
              induction l0 with
              | nil => rfl
              | cons u us ihu =>
                have hc := List.nodup_cons.mp hl0
                simp only [dedup, hc.1, ↓reduceIte, ihu hc.2]
            change ((FSet.ofList _).elems.map f).sum = _
            rw [hdedup_eq _ hnd_all]
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
            have hmapB : ((B.elems.map (fun b => (a, b))).map f) = B.elems.map (fun b => f (a, b)) := by
              rw [List.map_map]; rfl
            rw [hmapB]
            have hih := ih hcons.2
            change ((FSet.ofList _).elems.map f).sum = _ at hih
            have hnd_t : (t.flatMap (fun x => B.elems.map (fun b => (x, b)))).Nodup := by
              simp only [List.flatMap_cons, List.nodup_append] at hnd_all; exact hnd_all.2.1
            rw [hdedup_eq _ hnd_t] at hih
            rw [hih]; rfl
        exact h1 A.elems A.nodup
      rw [hprod_sum]
      apply FSet.sum_congr; intro s _
      change _ = ((dedup [(0, 0), (0, 1), (1, 0), (1, 1)]).map _).sum
      have hd : dedup ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Nat × Nat)) = [(0, 0), (0, 1), (1, 0), (1, 1)] := by decide
      rw [hd]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    rw [hP4_sum]
    -- Every nonzero term `repCount Γ Γ z > 0` has `z ∈ sumset Γ Γ`, and `liftPt` is injective on `P4`!
    let Good := FSet.filter (fun p : (Nat × Nat) × (Nat × Nat) => decide (liftPt p.2.1 p.2.2 p.1 ∈ sumset Γ Γ)) P4
    have hzero_drop : P4.sum (fun p => repCount Γ Γ (liftPt p.2.1 p.2.2 p.1) ^ 2) =
        Good.sum (fun p => repCount Γ Γ (liftPt p.2.1 p.2.2 p.1) ^ 2) := by
      have hsp := FSet.sum_filter_add_not (fun p : (Nat × Nat) × (Nat × Nat) =>
        decide (liftPt p.2.1 p.2.2 p.1 ∈ sumset Γ Γ)) P4 (fun p => repCount Γ Γ (liftPt p.2.1 p.2.2 p.1) ^ 2)
      have h0 : (FSet.filter (fun p => !decide (liftPt p.2.1 p.2.2 p.1 ∈ sumset Γ Γ)) P4).sum
          (fun p => repCount Γ Γ (liftPt p.2.1 p.2.2 p.1) ^ 2) = 0 := by
        have hz : ∀ p, p ∈ FSet.filter (fun p => !decide (liftPt p.2.1 p.2.2 p.1 ∈ sumset Γ Γ)) P4 →
            repCount Γ Γ (liftPt p.2.1 p.2.2 p.1) ^ 2 = 0 := by
          intro p hp
          have hnm : liftPt p.2.1 p.2.2 p.1 ∉ sumset Γ Γ := by
            have := (FSet.mem_filter.mp hp).2; simpa using this
          have hrc0 : repCount Γ Γ (liftPt p.2.1 p.2.2 p.1) = 0 := by
            unfold repCount
            cases he : (FSet.filter (fun q => decide (AbGroup.add q.1 q.2 = liftPt p.2.1 p.2.2 p.1)) (FSet.prod Γ Γ)).elems with
            | nil => unfold FSet.card; rw [he]; rfl
            | cons q _ =>
              exfalso
              have hq : q ∈ FSet.filter (fun q => decide (AbGroup.add q.1 q.2 = liftPt p.2.1 p.2.2 p.1)) (FSet.prod Γ Γ) := by
                change q ∈ (FSet.filter _ _).elems; rw [he]; exact List.mem_cons_self ..
              rcases FSet.mem_filter.mp hq with ⟨hqP, hqEq⟩
              rcases FSet.mem_prod.mp hqP with ⟨hq1, hq2⟩
              exact hnm (mem_sumset.mpr ⟨q.1, q.2, hq1, hq2, by simpa using hqEq⟩)
          rw [hrc0]
        rw [FSet.sum_congr hz, FSet.sum_const, Nat.mul_zero]
      dsimp only [Good]; omega
    rw [hzero_drop]
    -- `liftPt` maps `Good` injectively into `sumset Γ Γ`!
    have hinj : ∀ p₁ p₂, p₁ ∈ Good → p₂ ∈ Good →
        liftPt p₁.2.1 p₁.2.2 p₁.1 = liftPt p₂.2.1 p₂.2.2 p₂.1 → p₁ = p₂ := by
      intro ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ hp₁ hp₂ heq
      have hs₁ : s₁ ∈ MSet := (FSet.mem_prod.mp (FSet.mem_filter.mp hp₁).1).1
      have hs₂ : s₂ ∈ MSet := (FSet.mem_prod.mp (FSet.mem_filter.mp hp₂).1).1
      rcases FSet.mem_image.mp hs₁ with ⟨q₁, _, hq₁⟩
      rcases FSet.mem_image.mp hs₂ with ⟨q₂, _, hq₂⟩
      have hs1_lt : s₁.1 < P ∧ s₁.2 < P := by
        rw [← hq₁]; exact ⟨Nat.mod_lt _ hP, Nat.mod_lt _ hP⟩
      have hs2_lt : s₂.1 < P ∧ s₂.2 < P := by
        rw [← hq₂]; exact ⟨Nat.mod_lt _ hP, Nat.mod_lt _ hP⟩
      have hfst : (s₁.1 : Int) + (c₁.1 : Int) * (P : Int) = (s₂.1 : Int) + (c₂.1 : Int) * (P : Int) :=
        congrArg Prod.fst heq
      have hsnd : (s₁.2 : Int) + (c₁.2 : Int) * (P : Int) = (s₂.2 : Int) + (c₂.2 : Int) * (P : Int) :=
        congrArg Prod.snd heq
      have hc1_eq : c₁.1 = c₂.1 ∧ s₁.1 = s₂.1 := by
        have hmod := congrArg (fun z : Int => z % (P : Int)) hfst
        rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hs1_lt.1),
            Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hs2_lt.1)] at hmod
        have hs1e : s₁.1 = s₂.1 := Int.ofNat.inj hmod
        rw [hs1e] at hfst
        have hc : (c₁.1 : Int) * (P : Int) = (c₂.1 : Int) * (P : Int) := by omega
        have hci : (c₁.1 : Int) = (c₂.1 : Int) := Int.eq_of_mul_eq_mul_right (by omega : (P : Int) ≠ 0) hc
        exact ⟨Int.ofNat.inj hci, hs1e⟩
      have hc2_eq : c₁.2 = c₂.2 ∧ s₁.2 = s₂.2 := by
        have hmod := congrArg (fun z : Int => z % (P : Int)) hsnd
        rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hs1_lt.2),
            Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hs2_lt.2)] at hmod
        have hs2e : s₁.2 = s₂.2 := Int.ofNat.inj hmod
        rw [hs2e] at hsnd
        have hc : (c₁.2 : Int) * (P : Int) = (c₂.2 : Int) * (P : Int) := by omega
        have hci : (c₁.2 : Int) = (c₂.2 : Int) := Int.eq_of_mul_eq_mul_right (by omega : (P : Int) ≠ 0) hc
        exact ⟨Int.ofNat.inj hci, hs2e⟩
      exact Prod.ext (Prod.ext hc1_eq.2 hc2_eq.2) (Prod.ext hc1_eq.1 hc2_eq.1)
    -- Generic injective sum inequality: `Good.sum (f ∘ g) ≤ (sumset Γ Γ).sum f`!
    have hsum_inj : ∀ (l : List ((Nat × Nat) × (Nat × Nat))) (S : List (Int × Int))
        (g : (Nat × Nat) × (Nat × Nat) → Int × Int) (f : Int × Int → Nat),
        l.Nodup → S.Nodup → (∀ x ∈ l, g x ∈ S) →
        (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) →
        (l.map (fun x => f (g x))).sum ≤ (S.map f).sum := by
      intro l; induction l with
      | nil => intro S g f _ _ _ _; simp
      | cons a as ih =>
        intro S g f hndL hndS hmem hinjL
        have ⟨hna, hnd_as⟩ := List.nodup_cons.mp hndL
        have hga : g a ∈ S := hmem a (by simp)
        obtain ⟨S1, S2, rfl⟩ := List.append_of_mem hga
        have hnd_rem : (S1 ++ S2).Nodup := by
          rw [List.nodup_append] at hndS ⊢
          have hc := List.nodup_cons.mp hndS.2.1
          exact ⟨hndS.1, hc.2, fun u hu1 v hv2 => hndS.2.2 u hu1 v (List.mem_cons_of_mem _ hv2)⟩
        have hmem_as : ∀ x ∈ as, g x ∈ S1 ++ S2 := by
          intro x hx
          have hgx := hmem x (List.mem_cons_of_mem _ hx)
          simp only [List.mem_append, List.mem_cons] at hgx ⊢
          rcases hgx with h1 | h2 | h3
          · exact Or.inl h1
          · exfalso; exact hna ((hinjL x (List.mem_cons_of_mem _ hx) a (by simp) h2) ▸ hx)
          · exact Or.inr h3
        have hrec := ih (S1 ++ S2) g f hnd_as hnd_rem hmem_as
          (fun x hx y hy hxy => hinjL x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hrec ⊢
        omega
    exact hsum_inj Good.elems (sumset Γ Γ).elems (fun p => liftPt p.2.1 p.2.2 p.1)
      (fun z => repCount Γ Γ z ^ 2) Good.nodup (sumset Γ Γ).nodup
      (fun p hp => by have h : p ∈ Good := hp; exact (by simpa using (FSet.mem_filter.mp h).2 : liftPt p.2.1 p.2.2 p.1 ∈ sumset Γ Γ))
      (fun p₁ hp₁ p₂ hp₂ => hinj p₁ p₂ hp₁ hp₂)
  exact Nat.le_trans hsum4 (Nat.mul_le_mul_left 4 hsum_le_addEnergy)

/-! ### Section 2: BSG + Petridis–Plünnecke–Ruzsa `|6Γ₀ - 6Γ₀|` Bound in `ℤ²` -/

/-- Exact `negset` identity on iterated sumsets: `iterSum (negset A) n` and `negset (iterSum A n)` have equal elements. -/
private theorem mem_iterSum_negset {α : Type} [DecidableEq α] [AbGroup α]
    (A : FSet α) (n : Nat) (x : α) :
    x ∈ iterSum (negset A) n ↔ x ∈ negset (iterSum A n) := by
  induction n generalizing x with
  | zero =>
    simp only [iterSum, negset, FSet.mem_image, FSet.mem_singleton]
    constructor
    · rintro rfl; exact ⟨AbGroup.zero, rfl, AbGroup.neg_zero (α := α)⟩
    · rintro ⟨a, rfl, rfl⟩; exact AbGroup.neg_zero (α := α)
  | succ m ih =>
    constructor
    · intro hx
      rcases mem_sumset.mp hx with ⟨u, v, hu, hv, rfl⟩
      rcases FSet.mem_image.mp hv with ⟨b, hb, rfl⟩
      rcases FSet.mem_image.mp ((ih u).mp hu) with ⟨y, hy, rfl⟩
      exact FSet.mem_image.mpr ⟨AbGroup.add y b, mem_sumset.mpr ⟨y, b, hy, hb, rfl⟩, AbGroup.neg_add y b⟩
    · intro hx
      rcases FSet.mem_image.mp hx with ⟨z, hz, rfl⟩
      rcases mem_sumset.mp hz with ⟨y, b, hy, hb, rfl⟩
      exact mem_sumset.mpr ⟨AbGroup.neg y, AbGroup.neg b,
        (ih _).mpr (FSet.mem_image.mpr ⟨y, hy, rfl⟩), FSet.mem_image.mpr ⟨b, hb, rfl⟩, (AbGroup.neg_add y b).symm⟩

/-- Exact cardinality equality: `|diffset (iterSum A 6) (iterSum A 6)| = |diffset (iterSum (negset A) 6) (iterSum (negset A) 6)|`. -/
private theorem card_diffset_iterSum_negset {α : Type} [DecidableEq α] [AbGroup α]
    (A : FSet α) (m : Nat) :
    (diffset (iterSum A m) (iterSum A m)).card =
    (diffset (iterSum (negset A) m) (iterSum (negset A) m)).card := by
  apply FSet.card_eq_card_of_equiv; intro x
  simp only [mem_diffset]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    refine ⟨AbGroup.neg v, AbGroup.neg u,
      (mem_iterSum_negset A m _).mpr (FSet.mem_image.mpr ⟨v, hv, rfl⟩),
      (mem_iterSum_negset A m _).mpr (FSet.mem_image.mpr ⟨u, hu, rfl⟩), ?_⟩
    unfold AbGroup.sub; rw [AbGroup.neg_neg, AbGroup.add_comm]
  · rintro ⟨u, v, hu, hv, rfl⟩
    rcases FSet.mem_image.mp ((mem_iterSum_negset A m u).mp hu) with ⟨a, ha, rfl⟩
    rcases FSet.mem_image.mp ((mem_iterSum_negset A m v).mp hv) with ⟨b, hb, rfl⟩
    refine ⟨b, a, hb, ha, ?_⟩
    unfold AbGroup.sub; rw [AbGroup.neg_neg, AbGroup.add_comm]

/-- Combined BSG + Petridis–Plünnecke–Ruzsa theorem on the phase graph `Γ = graphLift H φ ⊆ ℤ²`:
    extracts `Γ₀ ⊆ Γ` with `|H| ≤ 32 K_E |Γ₀|` and `|6Γ₀ - 6Γ₀| ≤ (2^42 * K_E^10)^12 * |Γ₀|`. -/
theorem bsg_plunnecke_6diff_bound {P : Nat} (hP : 0 < P)
    (H : FSet Nat) (φ : Nat → Nat) (K_E : Nat)
    (hH_pos : 0 < H.card) (hK_E : 1 ≤ K_E)
    (hH_lt : ∀ h, h ∈ H → h < P) (hφ_lt : ∀ h, h ∈ H → φ h < P)
    (henergy : H.card ^ 3 ≤ K_E * modEnergy P H φ) :
    ∃ Γ₀ : FSet (Int × Int), Γ₀ ⊆ᶠ graphLift H φ ∧
      H.card ≤ 32 * K_E * Γ₀.card ∧
      (diffset (iterSum Γ₀ 6) (iterSum Γ₀ 6)).card ≤ (2 ^ 42 * K_E ^ 10) ^ 12 * Γ₀.card := by
  let Γ := graphLift H φ
  have hΓ_card : Γ.card = H.card := card_graphLift H φ
  have hΓ_pos : 0 < Γ.card := by rw [hΓ_card]; exact hH_pos
  have hlift := modEnergy_le_four_mul_addEnergy_graphLift hP H φ hH_lt hφ_lt
  have hΓ_en : Γ.card ^ 3 ≤ (4 * K_E) * addEnergy Γ Γ := by
    rw [hΓ_card]
    have h1 := Nat.mul_le_mul_left K_E hlift
    have h2 : K_E * (4 * addEnergy Γ Γ) = (4 * K_E) * addEnergy Γ Γ := by grind
    exact Nat.le_trans henergy (by rw [← h2]; exact h1)
  obtain ⟨Γ₀, hΓ₀_sub, hΓ₀_dens, hΓ₀_diff⟩ :=
    balog_szemeredi_gowers_unconditional Γ (4 * K_E) hΓ_pos (by omega) hΓ_en
  have hΓ₀_dens' : H.card ≤ 32 * K_E * Γ₀.card := by
    rw [hΓ_card] at hΓ₀_dens; grind
  have hΓ₀_pos : 0 < Γ₀.card := by
    by_cases h0 : Γ₀.card = 0
    · rw [h0, Nat.mul_zero] at hΓ₀_dens'; omega
    · omega
  have hdiff_eq_sum : (sumset Γ₀ (negset Γ₀)).card = (diffset Γ₀ Γ₀).card := by
    apply FSet.card_eq_card_of_equiv; intro x
    simp only [mem_sumset, mem_diffset, negset, FSet.mem_image]
    constructor
    · rintro ⟨a, v, ha, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a, b, ha, hb, rfl⟩
    · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, AbGroup.neg b, ha, ⟨b, hb, rfl⟩, rfl⟩
  have hsum_bd : (sumset Γ₀ (negset Γ₀)).card ≤ (2 ^ 42 * K_E ^ 10) * Γ₀.card := by
    rw [hdiff_eq_sum]
    have h1 : (diffset Γ₀ Γ₀).card ≤ 524288 * (4 * K_E) ^ 9 * (32 * K_E * Γ₀.card) :=
      Nat.le_trans hΓ₀_diff (Nat.mul_le_mul_left _ (by rw [hΓ_card]; exact hΓ₀_dens'))
    have hconst : 524288 * (4 * K_E) ^ 9 * (32 * K_E * Γ₀.card) = (2 ^ 42 * K_E ^ 10) * Γ₀.card := by
      have hp : (4 * K_E) ^ 9 = 4 ^ 9 * K_E ^ 9 := Nat.mul_pow 4 K_E 9
      have hc : 524288 * 4 ^ 9 * 32 = 2 ^ 42 := by decide
      have hk : K_E ^ 9 * K_E = K_E ^ 10 := (Nat.pow_succ K_E 9).symm
      rw [hp]
      calc 524288 * (4 ^ 9 * K_E ^ 9) * (32 * K_E * Γ₀.card)
          = (524288 * 4 ^ 9 * 32) * (K_E ^ 9 * K_E) * Γ₀.card := by ac_rfl
        _ = (2 ^ 42 * K_E ^ 10) * Γ₀.card := by rw [hc, hk]
    rwa [hconst] at h1
  have hpr := plunnecke_ruzsa_mixed Γ₀ (negset Γ₀) (2 ^ 42 * K_E ^ 10) 6 6 hΓ₀_pos hsum_bd
  rw [← card_diffset_iterSum_negset Γ₀ 6] at hpr
  exact ⟨Γ₀, hΓ₀_sub, hΓ₀_dens', hpr⟩

/-! ### Section 3: Exact Ruzsa 6-Modeling (`Γ₀ ⊆ [0, P)² → Γ₁ ⊆ Γ₀` Freiman 6-Isomorphic to `A' ⊆ ℤ/qℤ`) -/

/-- Exact Freiman 6-isomorphism from `Γ₁ ⊆ ℤ²` into `ℤ/qℤ`. -/
def IsFreiman6Iso (Γ₁ : FSet (Int × Int)) (q : Nat) (ψ : Int × Int → Nat) : Prop :=
  (∀ z, z ∈ Γ₁ → ψ z < q) ∧
  ∀ x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ : Int × Int,
    x₁ ∈ Γ₁ → x₂ ∈ Γ₁ → x₃ ∈ Γ₁ → x₄ ∈ Γ₁ → x₅ ∈ Γ₁ → x₆ ∈ Γ₁ →
    y₁ ∈ Γ₁ → y₂ ∈ Γ₁ → y₃ ∈ Γ₁ → y₄ ∈ Γ₁ → y₅ ∈ Γ₁ → y₆ ∈ Γ₁ →
    ((ψ x₁ + ψ x₂ + ψ x₃ + ψ x₄ + ψ x₅ + ψ x₆) % q =
     (ψ y₁ + ψ y₂ + ψ y₃ + ψ y₄ + ψ y₅ + ψ y₆) % q ↔
     (x₁.1 + x₂.1 + x₃.1 + x₄.1 + x₅.1 + x₆.1 = y₁.1 + y₂.1 + y₃.1 + y₄.1 + y₅.1 + y₆.1 ∧
      x₁.2 + x₂.2 + x₃.2 + x₄.2 + x₅.2 + x₆.2 = y₁.2 + y₂.2 + y₃.2 + y₄.2 + y₅.2 + y₆.2))

/-- Helper: `6 * Γ₀ - 6 * Γ₀` membership from 12 elements of `Γ₀`. -/
private theorem mem_diffset_iterSum6 {α : Type} [DecidableEq α] [AbGroup α]
    {A : FSet α} {x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ : α}
    (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hx₃ : x₃ ∈ A) (hx₄ : x₄ ∈ A) (hx₅ : x₅ ∈ A) (hx₆ : x₆ ∈ A)
    (hy₁ : y₁ ∈ A) (hy₂ : y₂ ∈ A) (hy₃ : y₃ ∈ A) (hy₄ : y₄ ∈ A) (hy₅ : y₅ ∈ A) (hy₆ : y₆ ∈ A) :
    AbGroup.sub
      (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add AbGroup.zero x₁) x₂) x₃) x₄) x₅) x₆)
      (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add AbGroup.zero y₁) y₂) y₃) y₄) y₅) y₆) ∈
    diffset (iterSum A 6) (iterSum A 6) := by
  have h6 : ∀ a₁ a₂ a₃ a₄ a₅ a₆, a₁ ∈ A → a₂ ∈ A → a₃ ∈ A → a₄ ∈ A → a₅ ∈ A → a₆ ∈ A →
      AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add AbGroup.zero a₁) a₂) a₃) a₄) a₅) a₆ ∈
      iterSum A 6 := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h1 h2 h3 h4 h5 h6
    have m0 : AbGroup.zero ∈ iterSum A 0 := FSet.mem_singleton.mpr rfl
    have m1 := mem_sumset.mpr ⟨_, a₁, m0, h1, rfl⟩
    have m2 := mem_sumset.mpr ⟨_, a₂, m1, h2, rfl⟩
    have m3 := mem_sumset.mpr ⟨_, a₃, m2, h3, rfl⟩
    have m4 := mem_sumset.mpr ⟨_, a₄, m3, h4, rfl⟩
    have m5 := mem_sumset.mpr ⟨_, a₅, m4, h5, rfl⟩
    exact mem_sumset.mpr ⟨_, a₆, m5, h6, rfl⟩
  exact mem_diffset.mpr ⟨_, _, h6 _ _ _ _ _ _ hx₁ hx₂ hx₃ hx₄ hx₅ hx₆,
    h6 _ _ _ _ _ _ hy₁ hy₂ hy₃ hy₄ hy₅ hy₆, rfl⟩

/-- Lower bound: for nonempty `A`, `|A| ≤ |diffset (iterSum A 6) (iterSum A 6)|`. -/
private theorem card_le_card_diffset_iterSum6 {α : Type} [DecidableEq α] [AbGroup α]
    (A : FSet α) (hA : 0 < A.card) :
    A.card ≤ (diffset (iterSum A 6) (iterSum A 6)).card := by
  have hne : A.elems ≠ [] := fun h => by unfold FSet.card at hA; rw [h] at hA; simp at hA
  obtain ⟨z₀, _, hAeq⟩ := List.exists_cons_of_ne_nil hne
  have hz₀ : z₀ ∈ A := by change z₀ ∈ A.elems; rw [hAeq]; simp
  let f : α → α := fun x =>
    AbGroup.sub
      (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add AbGroup.zero x) z₀) z₀) z₀) z₀) z₀)
      (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add AbGroup.zero z₀) z₀) z₀) z₀) z₀) z₀)
  apply FSet.card_le_of_inj f
  · intro x hx; exact mem_diffset_iterSum6 hx hz₀ hz₀ hz₀ hz₀ hz₀ hz₀ hz₀ hz₀ hz₀ hz₀ hz₀
  · intro x₁ x₂ _ _ heq
    have h1 : AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add AbGroup.zero x₁) z₀) z₀) z₀) z₀) z₀ =
        AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add AbGroup.zero x₂) z₀) z₀) z₀) z₀) z₀ :=
      AbGroup.add_right_cancel (by unfold f AbGroup.sub at heq; exact heq)
    have h2 := AbGroup.add_right_cancel (AbGroup.add_right_cancel (AbGroup.add_right_cancel (AbGroup.add_right_cancel (AbGroup.add_right_cancel h1))))
    rwa [AbGroup.zero_add, AbGroup.zero_add] at h2

/-- Factored helper for Ruzsa 6-modeling Case 2: existence of a collision-free multiplier `1 ≤ lam < R`. -/
private theorem ruzsa_exists_good_lam {R q M₆ : Nat}
    (hR_prime : IsPrimeNat R) (hR_ge64 : 64 ≤ R) (hq_128 : 128 ≤ q) (hq_lt_R : q < R)
    (hq_24M : 24 * M₆ < q) (Z : FSet Int) (hZ_card : Z.card ≤ M₆)
    (hZ_nz_mod : ∀ z, z ∈ Z → z % (R : Int) ≠ 0) :
    let Mq := R / (2 * q)
    let badRes : List Nat :=
      (List.range Mq).map (fun j => ((j + 1) * q) % R) ++
      (List.range Mq).map (fun j => (R - ((j + 1) * q) % R) % R)
    ∃ lam : Nat, 1 ≤ lam ∧ lam < R ∧
      Z.elems.any (fun z =>
        let rz := (((lam : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat
        badRes.contains rz) = false := by
  dsimp only
  let Mq := R / (2 * q)
  let badRes : List Nat :=
    (List.range Mq).map (fun j => ((j + 1) * q) % R) ++
    (List.range Mq).map (fun j => (R - ((j + 1) * q) % R) % R)
  have hbadRes_len : badRes.length ≤ R / q := by
    simp only [badRes, List.length_append, List.length_map, List.length_range]
    have h1 : 2 * Mq * q ≤ R := by
      dsimp only [Mq]; have h := Nat.mul_div_le R (2 * q); grind
    have h2 : 2 * Mq ≤ R / q := (Nat.le_div_iff_mul_le (by omega)).mpr h1
    omega
  let isBadLam : Nat → Bool := fun lam =>
    Z.elems.any (fun z =>
      let rz := (((lam : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat
      badRes.contains rz)
  let Lams : List Nat := (List.range (R - 1)).map (fun j => j + 1)
  have hLams_nd : Lams.Nodup := by
    dsimp only [Lams]
    have haux : ∀ l : List Nat, l.Nodup → (l.map (fun j => j + 1)).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a as ih =>
        have hc := List.nodup_cons.mp hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hc.2⟩
        rw [List.mem_map] at hm; obtain ⟨b, hb, heq⟩ := hm
        have : a = b := by omega
        subst this; exact hc.1 hb
    exact haux _ List.nodup_range
  have huniq_lam : ∀ z ∈ Z.elems, ∀ r : Nat,
      (Lams.filter (fun (lam : Nat) => decide ((((lam : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat = r))).length ≤ 1 := by
    intro z hz r
    let F := Lams.filter (fun (lam : Nat) => decide ((((lam : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat = r))
    have hF_nd : F.Nodup := List.Pairwise.filter _ hLams_nd
    change F.length ≤ 1
    cases hFeq : F with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b _ =>
        exfalso
        have hne : a ≠ b := by
          rw [hFeq] at hF_nd
          have hc := List.nodup_cons.mp hF_nd
          intro hab; subst hab; exact hc.1 (by simp)
        have haF : a ∈ F := by rw [hFeq]; simp
        have hbF : b ∈ F := by rw [hFeq]; simp
        have haL : a ∈ Lams := (List.mem_filter.mp haF).1
        have hbL : b ∈ Lams := (List.mem_filter.mp hbF).1
        have ha_bd : 1 ≤ a ∧ a < R := by
          dsimp only [Lams] at haL; rw [List.mem_map] at haL
          obtain ⟨j, hj, rfl⟩ := haL; rw [List.mem_range] at hj; omega
        have hb_bd : 1 ≤ b ∧ b < R := by
          dsimp only [Lams] at hbL; rw [List.mem_map] at hbL
          obtain ⟨j, hj, rfl⟩ := hbL; rw [List.mem_range] at hj; omega
        have ha_eq : (((a : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat = r := by
          simpa using (List.mem_filter.mp haF).2
        have hb_eq : (((b : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat = r := by
          simpa using (List.mem_filter.mp hbF).2
        have hnn_a : 0 ≤ ((a : Int) * z % (R : Int) + (R : Int)) % (R : Int) := Int.emod_nonneg _ (by omega)
        have hnn_b : 0 ≤ ((b : Int) * z % (R : Int) + (R : Int)) % (R : Int) := Int.emod_nonneg _ (by omega)
        have hmod_ab : ((a : Int) * z) % (R : Int) = ((b : Int) * z) % (R : Int) := by
          have h1 : ((a : Int) * z % (R : Int) + (R : Int)) % (R : Int) =
              ((b : Int) * z % (R : Int) + (R : Int)) % (R : Int) := by
            have := congrArg (fun n : Nat => (n : Int)) (ha_eq.trans hb_eq.symm)
            rwa [Int.toNat_of_nonneg hnn_a, Int.toNat_of_nonneg hnn_b] at this
          rwa [Int.add_emod_right, Int.add_emod_right, Int.emod_emod, Int.emod_emod] at h1
        have hdvd : (R : Int) ∣ (((a : Int) - (b : Int)) * z) := by
          apply Int.dvd_of_emod_eq_zero
          rw [Int.sub_mul, Int.sub_emod, hmod_ab, Int.sub_self, Int.zero_emod]
        let z0 : Nat := ((z % (R : Int) + (R : Int)) % (R : Int)).toNat
        have hz0_eq : (z0 : Int) = (z % (R : Int) + (R : Int)) % (R : Int) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have hz0_lt : z0 < R := by
          have hlt := Int.emod_lt_of_pos (z % (R : Int) + (R : Int)) (by omega : (0 : Int) < (R : Int)); omega
        have hz0_pos : 0 < z0 := by
          have hnz := hZ_nz_mod z hz
          by_cases h0 : z0 = 0
          · rw [h0] at hz0_eq
            have : z % (R : Int) = 0 := by
              have h1 : (z % (R : Int) + (R : Int)) % (R : Int) = z % (R : Int) := by
                rw [Int.add_emod_right, Int.emod_emod]
              omega
            exact absurd this hnz
          · omega
        let d0 : Nat := ((a : Int) - (b : Int)).natAbs
        have hd0_pos : 1 ≤ d0 := by dsimp only [d0]; omega
        have hd0_lt : d0 < R := by dsimp only [d0]; omega
        have hR_dvd_prod : R ∣ d0 * z0 := by
          have hmod_z0 : (z0 : Int) % (R : Int) = z % (R : Int) := by
            rw [hz0_eq, Int.add_emod_right, Int.emod_emod, Int.emod_emod]
          have hdvd_z0 : (R : Int) ∣ (((a : Int) - (b : Int)) * (z0 : Int)) := by
            apply Int.dvd_of_emod_eq_zero
            rw [Int.mul_emod, hmod_z0, ← Int.mul_emod]
            exact Int.emod_eq_zero_of_dvd hdvd
          have hdvd_abs : (R : Int) ∣ ((d0 * z0 : Nat) : Int) := by
            by_cases hge : b ≤ a
            · have heq : ((a : Int) - (b : Int)) = (d0 : Int) := by dsimp only [d0]; omega
              rw [heq, ← Int.natCast_mul] at hdvd_z0; exact hdvd_z0
            · have heq : ((a : Int) - (b : Int)) = -(d0 : Int) := by dsimp only [d0]; omega
              rw [heq, Int.neg_mul, ← Int.natCast_mul] at hdvd_z0
              exact Int.dvd_neg.mp hdvd_z0
          exact Int.ofNat_dvd.mp hdvd_abs
        rcases prime_dvd_mul hR_prime hR_dvd_prod with hRd | hRz
        · have := Nat.le_of_dvd (by omega) hRd; omega
        · have := Nat.le_of_dvd hz0_pos hRz; omega
  have hbad_le : (Lams.filter isBadLam).length ≤ Z.card * badRes.length := by
    have hind : ∀ (zs : List Int), (∀ z ∈ zs, z ∈ Z.elems) →
        (Lams.filter (fun (lam : Nat) => zs.any (fun z =>
          badRes.contains (((lam : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat))).length ≤
        zs.length * badRes.length := by
      intro zs; induction zs with
      | nil => intro _; simp
      | cons z0 zt ih =>
        intro hsub
        have hdisj : ∀ (l : List Nat) (p q : Nat → Bool),
            (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
          intro l p q; induction l with
          | nil => simp
          | cons u us ihu =>
            simp only [List.filter_cons]
            cases p u <;> cases q u <;> simp <;> omega
        have h1 := hdisj Lams
          (fun (lam : Nat) => badRes.contains (((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat)
          (fun (lam : Nat) => zt.any (fun z => badRes.contains (((lam : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat))
        have hsingle : ∀ (rs : List Nat),
            (Lams.filter (fun (lam : Nat) => rs.contains (((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat)).length ≤
            rs.length := by
          intro rs; induction rs with
          | nil => simp
          | cons r0 rt ihr =>
            have h2 := hdisj Lams
              (fun (lam : Nat) => decide ((((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat = r0))
              (fun (lam : Nat) => rt.contains (((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat)
            have hcb : ∀ (lam : Nat), (r0 :: rt).contains (((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat =
                (decide ((((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat = r0) ||
                 rt.contains (((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat) := by
              intro lam
              by_cases he : (((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat = r0
              · rw [he]; simp
              · have hne : ((((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat == r0) = false := beq_false_of_ne he
                simp only [List.contains_cons, hne, decide_eq_false he, Bool.false_or]
            have hcongr : Lams.filter (fun (lam : Nat) => (r0 :: rt).contains (((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat) =
                Lams.filter (fun (lam : Nat) => decide ((((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat = r0) ||
                  rt.contains (((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat) := by
              congr 1; funext lam; exact hcb lam
            rw [hcongr]
            have hu := huniq_lam z0 (hsub z0 (by simp)) r0
            simp only [List.length_cons]; omega
        have hrec := ih (fun z hz => hsub z (by simp [hz]))
        have hsing := hsingle badRes
        have hfeq : Lams.filter (fun (lam : Nat) => (z0 :: zt).any (fun z =>
            badRes.contains (((lam : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat)) =
            Lams.filter (fun (lam : Nat) =>
              badRes.contains (((lam : Int) * z0 % (R : Int) + (R : Int)) % (R : Int)).toNat ||
              zt.any (fun z => badRes.contains (((lam : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat)) := rfl
        rw [hfeq, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    exact hind Z.elems (fun _ h => h)
  have hbad_lt : (Lams.filter isBadLam).length < Lams.length := by
    have hlen : Lams.length = R - 1 := by simp [Lams]
    rw [hlen]
    have hmul1 : Z.card * badRes.length ≤ M₆ * (R / q) := Nat.mul_le_mul hZ_card hbadRes_len
    have hmul3 : (24 * M₆) * (R / q) < q * (R / q) := by
      have hpos : 0 < R / q := Nat.div_pos (by omega) (by omega)
      exact Nat.mul_lt_mul_of_pos_right hq_24M hpos
    have h24 : 24 * (M₆ * (R / q)) < R := by
      have h1 : q * (R / q) ≤ R := Nat.mul_div_le R q
      grind
    omega
  have hgood_pos : 0 < (Lams.filter (fun lam => !isBadLam lam)).length := by
    have hsum : ∀ (l : List Nat) (p : Nat → Bool),
        (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
      intro l p; induction l with
      | nil => simp
      | cons a as ih => simp only [List.filter_cons]; cases p a <;> simp <;> omega
    have := hsum Lams isBadLam; omega
  cases hgl : Lams.filter (fun lam => !isBadLam lam) with
  | nil => rw [hgl] at hgood_pos; simp at hgood_pos
  | cons lam _ =>
    have hmem : lam ∈ Lams.filter (fun lam => !isBadLam lam) := by rw [hgl]; simp
    rcases List.mem_filter.mp hmem with ⟨hL, hnb⟩
    dsimp only [Lams] at hL; rw [List.mem_map] at hL
    obtain ⟨j, hj, rfl⟩ := hL; rw [List.mem_range] at hj
    refine ⟨j + 1, by omega, by omega, ?_⟩
    cases hval : isBadLam (j + 1)
    · exact hval
    · rw [hval] at hnb; cases hnb

/-- Fast 6-term modular addition congruence. -/
private theorem mod_add6 (q a₁ a₂ a₃ a₄ a₅ a₆ : Nat) :
    (a₁ % q + a₂ % q + a₃ % q + a₄ % q + a₅ % q + a₆ % q) % q =
    (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) % q := by
  rw [Nat.add_mod _ (a₆ % q), Nat.add_mod _ (a₅ % q), Nat.add_mod _ (a₄ % q),
      Nat.add_mod _ (a₃ % q), Nat.add_mod (a₁ % q) (a₂ % q)]
  symm
  rw [Nat.add_mod _ a₆, Nat.add_mod _ a₅, Nat.add_mod _ a₄,
      Nat.add_mod _ a₃, Nat.add_mod a₁ a₂]
  simp only [Nat.mod_mod]

/-- **Ruzsa 6-Modeling Theorem (`ruzsa_6_modeling`):**
    Given `P ≥ 128`, nonempty `Γ₀ ⊆ [0, P)²`, and `|6Γ₀ - 6Γ₀| ≤ K₆ |Γ₀|`, produces a prime `q`
    with `128 ≤ q`, `24 * |Γ₀| < q`, a subset `Γ₁ ⊆ Γ₀` with `|Γ₀| ≤ 16 * |Γ₁|` and
    `q ≤ 4864 * K₆ * |Γ₁|`, and an exact Freiman 6-isomorphism `ψ : Γ₁ → ℤ/qℤ`! -/
theorem ruzsa_6_modeling {P : Nat} (hP : 128 ≤ P)
    (Γ₀ : FSet (Int × Int)) (K₆ : Nat)
    (hΓ₀_pos : 0 < Γ₀.card) (_hK₆ : 1 ≤ K₆)
    (hΓ₀_box : ∀ z, z ∈ Γ₀ → 0 ≤ z.1 ∧ z.1 < (P : Int) ∧ 0 ≤ z.2 ∧ z.2 < (P : Int))
    (h6diff : (diffset (iterSum Γ₀ 6) (iterSum Γ₀ 6)).card ≤ K₆ * Γ₀.card) :
    ∃ (q : Nat) (Γ₁ : FSet (Int × Int)) (ψ : Int × Int → Nat),
      IsPrimeNat q ∧ 128 ≤ q ∧ 24 * Γ₀.card < q ∧
      Γ₁ ⊆ᶠ Γ₀ ∧ Γ₀.card ≤ 16 * Γ₁.card ∧ q ≤ 4864 * K₆ * Γ₁.card ∧
      IsFreiman6Iso Γ₁ q ψ := by
  let D6 := diffset (iterSum Γ₀ 6) (iterSum Γ₀ 6)
  let M₆ := D6.card
  have hM₆_ge : Γ₀.card ≤ M₆ := card_le_card_diffset_iterSum6 Γ₀ hΓ₀_pos
  have hM₆_pos : 1 ≤ M₆ := by omega
  -- Choose prime `q` in `(max 128 (24 * M₆), 2 * max 128 (24 * M₆)]` via Bertrand's Postulate!
  let Qlo := max 128 (24 * M₆)
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := bertrand_postulate Qlo (by dsimp only [Qlo]; omega)
  have hq_128 : 128 ≤ q := by dsimp only [Qlo] at hq_gt; omega
  have hq_24M : 24 * M₆ < q := by dsimp only [Qlo] at hq_gt; omega
  have hq_24Γ : 24 * Γ₀.card < q := by omega
  have hq_ub : q ≤ 304 * K₆ * Γ₀.card := by
    have h1 : Qlo ≤ 152 * M₆ := by dsimp only [Qlo]; omega
    have h2 : q ≤ 304 * M₆ := by omega
    have h3 : 304 * M₆ ≤ 304 * (K₆ * Γ₀.card) := Nat.mul_le_mul_left 304 h6diff
    grind
  -- Linearization `ι(x, y) = x + 12 * P * y ∈ [0, 12 * P²)` is a Freiman 6-isomorphism on `[0, P)²`!
  let ι : Int × Int → Int := fun z => z.1 + (12 * P : Int) * z.2
  have hι_iso : ∀ x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ : Int × Int,
      x₁ ∈ Γ₀ → x₂ ∈ Γ₀ → x₃ ∈ Γ₀ → x₄ ∈ Γ₀ → x₅ ∈ Γ₀ → x₆ ∈ Γ₀ →
      y₁ ∈ Γ₀ → y₂ ∈ Γ₀ → y₃ ∈ Γ₀ → y₄ ∈ Γ₀ → y₅ ∈ Γ₀ → y₆ ∈ Γ₀ →
      ι x₁ + ι x₂ + ι x₃ + ι x₄ + ι x₅ + ι x₆ = ι y₁ + ι y₂ + ι y₃ + ι y₄ + ι y₅ + ι y₆ →
      (x₁.1 + x₂.1 + x₃.1 + x₄.1 + x₅.1 + x₆.1 = y₁.1 + y₂.1 + y₃.1 + y₄.1 + y₅.1 + y₆.1 ∧
       x₁.2 + x₂.2 + x₃.2 + x₄.2 + x₅.2 + x₆.2 = y₁.2 + y₂.2 + y₃.2 + y₄.2 + y₅.2 + y₆.2) := by
    intro x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hy₁ hy₂ hy₃ hy₄ hy₅ hy₆ heq
    have bx₁ := hΓ₀_box x₁ hx₁; have bx₂ := hΓ₀_box x₂ hx₂; have bx₃ := hΓ₀_box x₃ hx₃
    have bx₄ := hΓ₀_box x₄ hx₄; have bx₅ := hΓ₀_box x₅ hx₅; have bx₆ := hΓ₀_box x₆ hx₆
    have by₁ := hΓ₀_box y₁ hy₁; have by₂ := hΓ₀_box y₂ hy₂; have by₃ := hΓ₀_box y₃ hy₃
    have by₄ := hΓ₀_box y₄ hy₄; have by₅ := hΓ₀_box y₅ hy₅; have by₆ := hΓ₀_box y₆ hy₆
    let dx := (x₁.1 + x₂.1 + x₃.1 + x₄.1 + x₅.1 + x₆.1) - (y₁.1 + y₂.1 + y₃.1 + y₄.1 + y₅.1 + y₆.1)
    let dy := (y₁.2 + y₂.2 + y₃.2 + y₄.2 + y₅.2 + y₆.2) - (x₁.2 + x₂.2 + x₃.2 + x₄.2 + x₅.2 + x₆.2)
    have hrel : dx = (12 * (P : Int)) * dy := by dsimp only [dx, dy, ι] at heq ⊢; grind
    have hdx_bd : -(6 * (P : Int)) < dx ∧ dx < 6 * (P : Int) := by dsimp only [dx]; omega
    have hdy0 : dy = 0 := by
      by_cases hp : 1 ≤ dy
      · have : 12 * (P : Int) ≤ dx := by
          rw [hrel]; have := Int.mul_le_mul_of_nonneg_left hp (by omega : (0 : Int) ≤ 12 * (P : Int)); grind
        omega
      · by_cases hn : dy ≤ -1
        · have : dx ≤ -(12 * (P : Int)) := by
            rw [hrel]; have := Int.mul_le_mul_of_nonneg_left hn (by omega : (0 : Int) ≤ 12 * (P : Int)); grind
          omega
        · omega
    have hdx0 : dx = 0 := by rw [hrel, hdy0, Int.mul_zero]
    dsimp only [dx, dy] at hdx0 hdy0; omega
  have hι_range : ∀ z, z ∈ Γ₀ → 0 ≤ ι z ∧ ι z < (12 * P * P : Int) := by
    intro z hz
    have bz := hΓ₀_box z hz
    dsimp only [ι]
    constructor
    · have : (0 : Int) ≤ (12 * (P : Int)) * z.2 := Int.mul_nonneg (by omega) bz.2.2.1
      omega
    · have h1 : z.2 ≤ (P : Int) - 1 := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ 12 * (P : Int))
      grind
  -- Case 1: `144 * P² < q` — direct reduction `z ↦ (ι z).toNat` is ALREADY a Freiman 6-isomorphism on ALL of `Γ₀`!
  by_cases hq_huge : 144 * P * P < q
  · refine ⟨q, Γ₀, fun z => (ι z).toNat, hq_prime, hq_128, hq_24Γ, fun _ h => h, by omega, ?_, ?_⟩
    · have h1 : 304 * K₆ * Γ₀.card ≤ 4864 * K₆ * Γ₀.card :=
        Nat.mul_le_mul_right Γ₀.card (Nat.mul_le_mul_right K₆ (by decide))
      omega
    · have htn : ∀ z, z ∈ Γ₀ → ((ι z).toNat : Int) = ι z := fun z hz => Int.toNat_of_nonneg (hι_range z hz).1
      have htn_lt : ∀ z, z ∈ Γ₀ → (ι z).toNat < 12 * P * P := by
        intro z hz; have hr := hι_range z hz; have he := htn z hz
        have : (((ι z).toNat : Int)) < ((12 * P * P : Nat) : Int) := by
          rw [he]; simp only [Int.natCast_mul]; exact hr.2
        exact Int.ofNat_lt.mp this
      refine ⟨fun z hz => ?_, ?_⟩
      · have h1 := htn_lt z hz
        have h2 : 12 * P * P < 144 * P * P := by have := Nat.mul_pos (by omega : 0 < P) (by omega : 0 < P); grind
        change (ι z).toNat < q; omega
      · intro x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hy₁ hy₂ hy₃ hy₄ hy₅ hy₆
        have r1 := htn_lt x₁ hx₁; have r2 := htn_lt x₂ hx₂; have r3 := htn_lt x₃ hx₃
        have r4 := htn_lt x₄ hx₄; have r5 := htn_lt x₅ hx₅; have r6 := htn_lt x₆ hx₆
        have s1 := htn_lt y₁ hy₁; have s2 := htn_lt y₂ hy₂; have s3 := htn_lt y₃ hy₃
        have s4 := htn_lt y₄ hy₄; have s5 := htn_lt y₅ hy₅; have s6 := htn_lt y₆ hy₆
        have h612 : 6 * (12 * P * P) ≤ 144 * P * P := by have := Nat.mul_pos (by omega : 0 < P) (by omega : 0 < P); grind
        have hsum_lt_x : (ι x₁).toNat + (ι x₂).toNat + (ι x₃).toNat + (ι x₄).toNat + (ι x₅).toNat + (ι x₆).toNat < q := by omega
        have hsum_lt_y : (ι y₁).toNat + (ι y₂).toNat + (ι y₃).toNat + (ι y₄).toNat + (ι y₅).toNat + (ι y₆).toNat < q := by omega
        rw [Nat.mod_eq_of_lt hsum_lt_x, Nat.mod_eq_of_lt hsum_lt_y]
        constructor
        · intro heq
          apply hι_iso x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hy₁ hy₂ hy₃ hy₄ hy₅ hy₆
          have hcast : (((ι x₁).toNat + (ι x₂).toNat + (ι x₃).toNat + (ι x₄).toNat + (ι x₅).toNat + (ι x₆).toNat : Nat) : Int) =
              (((ι y₁).toNat + (ι y₂).toNat + (ι y₃).toNat + (ι y₄).toNat + (ι y₅).toNat + (ι y₆).toNat : Nat) : Int) :=
            congrArg Nat.cast heq
          simp only [Int.natCast_add] at hcast
          rw [htn x₁ hx₁, htn x₂ hx₂, htn x₃ hx₃, htn x₄ hx₄, htn x₅ hx₅, htn x₆ hx₆,
              htn y₁ hy₁, htn y₂ hy₂, htn y₃ hy₃, htn y₄ hy₄, htn y₅ hy₅, htn y₆ hy₆] at hcast
          exact hcast
        · intro ⟨he1, he2⟩
          have hιeq : ι x₁ + ι x₂ + ι x₃ + ι x₄ + ι x₅ + ι x₆ = ι y₁ + ι y₂ + ι y₃ + ι y₄ + ι y₅ + ι y₆ := by
            dsimp only [ι]; grind
          apply Int.ofNat.inj
          simp only [Int.ofNat_eq_natCast, Int.natCast_add]
          rw [htn x₁ hx₁, htn x₂ hx₂, htn x₃ hx₃, htn x₄ hx₄, htn x₅ hx₅, htn x₆ hx₆,
              htn y₁ hy₁, htn y₂ hy₂, htn y₃ hy₃, htn y₄ hy₄, htn y₅ hy₅, htn y₆ hy₆]
          exact hιeq
  -- Case 2: `q ≤ 144 * P²` — choose prime `R ∈ (144 * P², 288 * P²]` via Bertrand's Postulate!
  · obtain ⟨R, hR_prime, hR_gt, _⟩ := bertrand_postulate (144 * P * P) (by have := Nat.mul_pos (by omega : 0 < P) (by omega : 0 < P); omega)
    have hq_lt_R : q < R := by omega
    have hR_ge64 : 64 ≤ R := by have := Nat.mul_pos (by omega : 0 < P) (by omega : 0 < P); omega
    let Z : FSet Int := FSet.filter (fun z => decide (z ≠ 0)) (FSet.image ι D6)
    have hZ_card : Z.card ≤ M₆ :=
      Nat.le_trans (FSet.card_le_card_of_subset (fun _ h => (FSet.mem_filter.mp h).1)) (FSet.card_image_le ι D6)
    have hZ_nz_mod : ∀ z, z ∈ Z → z % (R : Int) ≠ 0 := by
      intro z hz
      rcases FSet.mem_filter.mp hz with ⟨hzIm, hnzb⟩
      have hnz : z ≠ 0 := by simpa using hnzb
      rcases FSet.mem_image.mp hzIm with ⟨d, hd, rfl⟩
      rcases mem_diffset.mp hd with ⟨u, v, hu, hv, rfl⟩
      have hiter_bd : ∀ k (w : Int × Int), w ∈ iterSum Γ₀ k → 0 ≤ ι w ∧ ι w ≤ (k : Int) * (12 * (P : Int) * (P : Int)) := by
        intro k; induction k with
        | zero =>
          intro w hw; rw [iterSum, FSet.mem_singleton] at hw; subst hw
          have hz0 : ι AbGroup.zero = 0 := by dsimp only [ι]; change (0 : Int) + (12 * (P : Int)) * 0 = 0; omega
          rw [hz0]; omega
        | succ m ihm =>
          intro w hw; rcases mem_sumset.mp hw with ⟨a, b, ha, hb, rfl⟩
          have ha_b := ihm a ha; have hb_b := hι_range b hb
          have hadd : ι (AbGroup.add a b) = ι a + ι b := by
            dsimp only [ι]; change (a.1 + b.1) + (12 * (P : Int)) * (a.2 + b.2) = _; grind
          rw [hadd]
          have h1 : ((m + 1 : Nat) : Int) * (12 * (P : Int) * (P : Int)) =
              (m : Int) * (12 * (P : Int) * (P : Int)) + 12 * (P : Int) * (P : Int) := by
            simp only [Int.natCast_add, Int.natCast_one]; grind
          omega
      have hu_b := hiter_bd 6 u hu
      have hv_b := hiter_bd 6 v hv
      have hsub : ι (AbGroup.sub u v) = ι u - ι v := by
        dsimp only [ι]; change (u.1 + -v.1) + (12 * (P : Int)) * (u.2 + -v.2) = _; grind
      rw [hsub] at hnz ⊢
      have hltR : -(R : Int) < ι u - ι v ∧ ι u - ι v < (R : Int) := by
        have h72 : 6 * (12 * (P : Int) * (P : Int)) = ((72 * P * P : Nat) : Int) := by
          simp only [Int.natCast_mul]; grind
        have hR72 : ((72 * P * P : Nat) : Int) < (R : Int) := by
          have : 72 * P * P < 144 * P * P := by have := Nat.mul_pos (by omega : 0 < P) (by omega : 0 < P); grind
          exact Int.ofNat_lt.mpr (by omega)
        omega
      intro hdiv0
      have hdvd : (R : Int) ∣ (ι u - ι v) := Int.dvd_of_emod_eq_zero hdiv0
      obtain ⟨k, hk⟩ := hdvd
      by_cases hk0 : k = 0
      · rw [hk0, Int.mul_zero] at hk; exact hnz hk
      · by_cases hkp : 1 ≤ k
        · have := Int.mul_le_mul_of_nonneg_left hkp (by omega : (0 : Int) ≤ (R : Int)); omega
        · have hkn : k ≤ -1 := by omega
          have := Int.mul_le_mul_of_nonneg_left hkn (by omega : (0 : Int) ≤ (R : Int)); omega
    let Mq := R / (2 * q)
    let badRes : List Nat :=
      (List.range Mq).map (fun j => ((j + 1) * q) % R) ++
      (List.range Mq).map (fun j => (R - ((j + 1) * q) % R) % R)
    let isBadLam : Nat → Bool := fun lam =>
      Z.elems.any (fun z =>
        let rz := (((lam : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat
        badRes.contains rz)
    obtain ⟨lam, hlam1, hlamR, hlam_good⟩ :=
      ruzsa_exists_good_lam hR_prime hR_ge64 hq_128 hq_lt_R hq_24M Z hZ_card hZ_nz_mod
    -- Partition `Γ₀` into 16 buckets by `bucket z := (((lam * (ι z).toNat) % R) * 16) / R ∈ [0, 15]`!
    let hashR : Int × Int → Nat := fun z => (lam * (ι z).toNat) % R
    let bucket : Int × Int → Nat := fun z => (hashR z * 16) / R
    have hbucket_lt : ∀ z ∈ Γ₀.elems, bucket z < 16 := by
      intro z _
      dsimp only [bucket]
      have hr : hashR z < R := Nat.mod_lt _ (by omega)
      have hmul : hashR z * 16 < R * 16 := Nat.mul_lt_mul_of_pos_right hr (by omega)
      exact Nat.div_lt_of_lt_mul hmul
    obtain ⟨b, hb16, hfib_b⟩ := fiber_pigeonhole Γ₀.elems (by omega : 0 < 16) bucket hbucket_lt
    let Γ₁ : FSet (Int × Int) := FSet.filter (fun z => decide (bucket z = b)) Γ₀
    have hΓ₁_sub : Γ₁ ⊆ᶠ Γ₀ := fun _ h => (FSet.mem_filter.mp h).1
    have hΓ₁_card : Γ₀.card ≤ 16 * Γ₁.card := hfib_b
    have hq_ub1 : q ≤ 4864 * K₆ * Γ₁.card := by
      have h1 := Nat.mul_le_mul_left (304 * K₆) hΓ₁_card
      have h2 : 304 * K₆ * (16 * Γ₁.card) = 4864 * K₆ * Γ₁.card := by grind
      omega
    let ψ : Int × Int → Nat := fun z => hashR z % q
    refine ⟨q, Γ₁, ψ, hq_prime, hq_128, hq_24Γ, hΓ₁_sub, hΓ₁_card, hq_ub1, ?_⟩
    have hbuck_bd : ∀ u v : Int × Int, u ∈ Γ₁ → v ∈ Γ₁ →
        16 * ((hashR u : Int) - (hashR v : Int)).natAbs < R := by
      intro u v hu hv
      have hbu : bucket u = b := by simpa using (FSet.mem_filter.mp hu).2
      have hbv : bucket v = b := by simpa using (FSet.mem_filter.mp hv).2
      have hdu := Nat.div_add_mod (hashR u * 16) R
      have hdv := Nat.div_add_mod (hashR v * 16) R
      have hru : hashR u * 16 % R < R := Nat.mod_lt _ (by omega)
      have hrv : hashR v * 16 % R < R := Nat.mod_lt _ (by omega)
      change R * bucket u + hashR u * 16 % R = hashR u * 16 at hdu
      change R * bucket v + hashR v * 16 % R = hashR v * 16 at hdv
      rw [hbu] at hdu; rw [hbv] at hdv
      have h1 : (hashR u * 16 : Int) = (R : Int) * (b : Int) + ((hashR u * 16 % R : Nat) : Int) := by
        have := congrArg (fun n : Nat => (n : Int)) hdu.symm; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
      have h2 : (hashR v * 16 : Int) = (R : Int) * (b : Int) + ((hashR v * 16 % R : Nat) : Int) := by
        have := congrArg (fun n : Nat => (n : Int)) hdv.symm; simp only [Int.natCast_add, Int.natCast_mul] at this; exact this
      omega
    have hD_lt_of : ∀ x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ : Int × Int,
        x₁ ∈ Γ₁ → x₂ ∈ Γ₁ → x₃ ∈ Γ₁ → x₄ ∈ Γ₁ → x₅ ∈ Γ₁ → x₆ ∈ Γ₁ →
        y₁ ∈ Γ₁ → y₂ ∈ Γ₁ → y₃ ∈ Γ₁ → y₄ ∈ Γ₁ → y₅ ∈ Γ₁ → y₆ ∈ Γ₁ →
        2 * (((hashR x₁ : Int) + hashR x₂ + hashR x₃ + hashR x₄ + hashR x₅ + hashR x₆) -
             ((hashR y₁ : Int) + hashR y₂ + hashR y₃ + hashR y₄ + hashR y₅ + hashR y₆)).natAbs < R := by
      intro x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hy₁ hy₂ hy₃ hy₄ hy₅ hy₆
      have b1 := hbuck_bd x₁ y₁ hx₁ hy₁; have b2 := hbuck_bd x₂ y₂ hx₂ hy₂
      have b3 := hbuck_bd x₃ y₃ hx₃ hy₃; have b4 := hbuck_bd x₄ y₄ hx₄ hy₄
      have b5 := hbuck_bd x₅ y₅ hx₅ hy₅; have b6 := hbuck_bd x₆ y₆ hx₆ hy₆
      have hsum : ((hashR x₁ : Int) + hashR x₂ + hashR x₃ + hashR x₄ + hashR x₅ + hashR x₆) -
          ((hashR y₁ : Int) + hashR y₂ + hashR y₃ + hashR y₄ + hashR y₅ + hashR y₆) =
          ((((((hashR x₁ : Int) - hashR y₁) + ((hashR x₂ : Int) - hashR y₂)) +
              ((hashR x₃ : Int) - hashR y₃)) + ((hashR x₄ : Int) - hashR y₄)) +
              ((hashR x₅ : Int) - hashR y₅)) + ((hashR x₆ : Int) - hashR y₆) := by omega
      rw [hsum]
      have t1 := Int.natAbs_add_le (((((hashR x₁ : Int) - hashR y₁) + ((hashR x₂ : Int) - hashR y₂)) + ((hashR x₃ : Int) - hashR y₃)) + ((hashR x₄ : Int) - hashR y₄) + ((hashR x₅ : Int) - hashR y₅)) ((hashR x₆ : Int) - hashR y₆)
      have t2 := Int.natAbs_add_le ((((hashR x₁ : Int) - hashR y₁) + ((hashR x₂ : Int) - hashR y₂)) + ((hashR x₃ : Int) - hashR y₃) + ((hashR x₄ : Int) - hashR y₄)) ((hashR x₅ : Int) - hashR y₅)
      have t3 := Int.natAbs_add_le (((hashR x₁ : Int) - hashR y₁) + ((hashR x₂ : Int) - hashR y₂) + ((hashR x₃ : Int) - hashR y₃)) ((hashR x₄ : Int) - hashR y₄)
      have t4 := Int.natAbs_add_le (((hashR x₁ : Int) - hashR y₁) + ((hashR x₂ : Int) - hashR y₂)) ((hashR x₃ : Int) - hashR y₃)
      have t5 := Int.natAbs_add_le ((hashR x₁ : Int) - hashR y₁) ((hashR x₂ : Int) - hashR y₂)
      omega
    refine ⟨fun z _ => Nat.mod_lt _ (by omega), ?_⟩
    intro x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hy₁ hy₂ hy₃ hy₄ hy₅ hy₆
    have hx₁₀ := hΓ₁_sub x₁ hx₁; have hx₂₀ := hΓ₁_sub x₂ hx₂; have hx₃₀ := hΓ₁_sub x₃ hx₃
    have hx₄₀ := hΓ₁_sub x₄ hx₄; have hx₅₀ := hΓ₁_sub x₅ hx₅; have hx₆₀ := hΓ₁_sub x₆ hx₆
    have hy₁₀ := hΓ₁_sub y₁ hy₁; have hy₂₀ := hΓ₁_sub y₂ hy₂; have hy₃₀ := hΓ₁_sub y₃ hy₃
    have hy₄₀ := hΓ₁_sub y₄ hy₄; have hy₅₀ := hΓ₁_sub y₅ hy₅; have hy₆₀ := hΓ₁_sub y₆ hy₆
    let D : Int :=
      ((hashR x₁ : Int) + hashR x₂ + hashR x₃ + hashR x₄ + hashR x₅ + hashR x₆) -
      ((hashR y₁ : Int) + hashR y₂ + hashR y₃ + hashR y₄ + hashR y₅ + hashR y₆)
    have hD_lt : 2 * D.natAbs < R :=
      hD_lt_of x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hy₁ hy₂ hy₃ hy₄ hy₅ hy₆
    constructor
    · intro hmodq
      -- And `q ∣ D`!
      have hq_dvd_D : (q : Int) ∣ D := by
        apply Int.dvd_of_emod_eq_zero
        have hx_mod : (((hashR x₁ + hashR x₂ + hashR x₃ + hashR x₄ + hashR x₅ + hashR x₆) % q : Nat) : Int) =
            (((ψ x₁ + ψ x₂ + ψ x₃ + ψ x₄ + ψ x₅ + ψ x₆) % q : Nat) : Int) :=
          congrArg Nat.cast (mod_add6 q (hashR x₁) (hashR x₂) (hashR x₃) (hashR x₄) (hashR x₅) (hashR x₆)).symm
        have hy_mod : (((hashR y₁ + hashR y₂ + hashR y₃ + hashR y₄ + hashR y₅ + hashR y₆) % q : Nat) : Int) =
            (((ψ y₁ + ψ y₂ + ψ y₃ + ψ y₄ + ψ y₅ + ψ y₆) % q : Nat) : Int) :=
          congrArg Nat.cast (mod_add6 q (hashR y₁) (hashR y₂) (hashR y₃) (hashR y₄) (hashR y₅) (hashR y₆)).symm
        have hxy : (((hashR x₁ + hashR x₂ + hashR x₃ + hashR x₄ + hashR x₅ + hashR x₆ : Nat) : Int)) % (q : Int) =
            (((hashR y₁ + hashR y₂ + hashR y₃ + hashR y₄ + hashR y₅ + hashR y₆ : Nat) : Int)) % (q : Int) := by
          rw [← Int.natCast_emod, ← Int.natCast_emod, hx_mod, hy_mod, hmodq]
        have hD_eq : D = (((hashR x₁ + hashR x₂ + hashR x₃ + hashR x₄ + hashR x₅ + hashR x₆ : Nat) : Int)) -
            (((hashR y₁ + hashR y₂ + hashR y₃ + hashR y₄ + hashR y₅ + hashR y₆ : Nat) : Int)) := by
          dsimp only [D]; simp only [Int.natCast_add]
        rw [hD_eq, Int.sub_emod, hxy, Int.sub_self, Int.zero_emod]
      -- And `z := ∑ ι x_i - ∑ ι y_i` satisfies `(lam * z) % R = D % R`!
      let z : Int := (ι x₁ + ι x₂ + ι x₃ + ι x₄ + ι x₅ + ι x₆) - (ι y₁ + ι y₂ + ι y₃ + ι y₄ + ι y₅ + ι y₆)
      have hz_eq_ι : z = ι (AbGroup.sub
          (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add AbGroup.zero x₁) x₂) x₃) x₄) x₅) x₆)
          (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add (AbGroup.add AbGroup.zero y₁) y₂) y₃) y₄) y₅) y₆)) := by
        have hlin : ∀ (c a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ u₁ u₂ u₃ u₄ u₅ u₆ v₁ v₂ v₃ v₄ v₅ v₆ : Int),
            ((a₁ + c * u₁) + (a₂ + c * u₂) + (a₃ + c * u₃) + (a₄ + c * u₄) + (a₅ + c * u₅) + (a₆ + c * u₆)) -
            ((b₁ + c * v₁) + (b₂ + c * v₂) + (b₃ + c * v₃) + (b₄ + c * v₄) + (b₅ + c * v₅) + (b₆ + c * v₆)) =
            ((0 + a₁ + a₂ + a₃ + a₄ + a₅ + a₆) + -(0 + b₁ + b₂ + b₃ + b₄ + b₅ + b₆)) +
            c * ((0 + u₁ + u₂ + u₃ + u₄ + u₅ + u₆) + -(0 + v₁ + v₂ + v₃ + v₄ + v₅ + v₆)) := by
          intro c a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ u₁ u₂ u₃ u₄ u₅ u₆ v₁ v₂ v₃ v₄ v₅ v₆
          simp only [Int.mul_add, Int.mul_neg, Int.zero_add]; omega
        exact hlin (12 * (P : Int)) x₁.1 x₂.1 x₃.1 x₄.1 x₅.1 x₆.1 y₁.1 y₂.1 y₃.1 y₄.1 y₅.1 y₆.1
          x₁.2 x₂.2 x₃.2 x₄.2 x₅.2 x₆.2 y₁.2 y₂.2 y₃.2 y₄.2 y₅.2 y₆.2
      have hcong_R : ((lam : Int) * z) % (R : Int) = D % (R : Int) := by
        have hhash_mod : ∀ u, u ∈ Γ₀ → ((hashR u : Int)) % (R : Int) = ((lam : Int) * ι u) % (R : Int) := by
          intro u hu
          have hr := hι_range u hu
          have hu_eq : ((ι u).toNat : Int) = ι u := Int.toNat_of_nonneg hr.1
          dsimp only [hashR]
          rw [Int.natCast_emod, Int.natCast_mul, hu_eq, Int.emod_emod]
        have hR_sub : (R : Int) ∣ ((lam : Int) * z - D) := by
          have hterm : ∀ u, u ∈ Γ₀ → (R : Int) ∣ ((lam : Int) * ι u - (hashR u : Int)) := by
            intro u hu; apply Int.dvd_of_emod_eq_zero
            rw [Int.sub_emod, hhash_mod u hu, Int.sub_self, Int.zero_emod]
          have hrew : (lam : Int) * z - D =
              ((lam : Int) * ι x₁ - hashR x₁) + ((lam : Int) * ι x₂ - hashR x₂) +
              ((lam : Int) * ι x₃ - hashR x₃) + ((lam : Int) * ι x₄ - hashR x₄) +
              ((lam : Int) * ι x₅ - hashR x₅) + ((lam : Int) * ι x₆ - hashR x₆) -
              (((lam : Int) * ι y₁ - hashR y₁) + ((lam : Int) * ι y₂ - hashR y₂) +
               ((lam : Int) * ι y₃ - hashR y₃) + ((lam : Int) * ι y₄ - hashR y₄) +
               ((lam : Int) * ι y₅ - hashR y₅) + ((lam : Int) * ι y₆ - hashR y₆)) := by
            have hlin : ∀ (c a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ u₁ u₂ u₃ u₄ u₅ u₆ v₁ v₂ v₃ v₄ v₅ v₆ : Int),
                c * ((a₁ + a₂ + a₃ + a₄ + a₅ + a₆) - (b₁ + b₂ + b₃ + b₄ + b₅ + b₆)) -
                ((u₁ + u₂ + u₃ + u₄ + u₅ + u₆) - (v₁ + v₂ + v₃ + v₄ + v₅ + v₆)) =
                (c * a₁ - u₁) + (c * a₂ - u₂) + (c * a₃ - u₃) + (c * a₄ - u₄) + (c * a₅ - u₅) + (c * a₆ - u₆) -
                ((c * b₁ - v₁) + (c * b₂ - v₂) + (c * b₃ - v₃) + (c * b₄ - v₄) + (c * b₅ - v₅) + (c * b₆ - v₆)) := by
              intro c a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ u₁ u₂ u₃ u₄ u₅ u₆ v₁ v₂ v₃ v₄ v₅ v₆
              simp only [Int.mul_sub, Int.mul_add]; omega
            exact hlin (lam : Int) (ι x₁) (ι x₂) (ι x₃) (ι x₄) (ι x₅) (ι x₆) (ι y₁) (ι y₂) (ι y₃) (ι y₄) (ι y₅) (ι y₆)
              (hashR x₁) (hashR x₂) (hashR x₃) (hashR x₄) (hashR x₅) (hashR x₆) (hashR y₁) (hashR y₂) (hashR y₃) (hashR y₄) (hashR y₅) (hashR y₆)
          rw [hrew]
          exact Int.dvd_sub
            (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (hterm x₁ hx₁₀) (hterm x₂ hx₂₀))
              (hterm x₃ hx₃₀)) (hterm x₄ hx₄₀)) (hterm x₅ hx₅₀)) (hterm x₆ hx₆₀))
            (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (hterm y₁ hy₁₀) (hterm y₂ hy₂₀))
              (hterm y₃ hy₃₀)) (hterm y₄ hy₄₀)) (hterm y₅ hy₅₀)) (hterm y₆ hy₆₀))
        obtain ⟨k, hk⟩ := hR_sub
        have h1 : (lam : Int) * z = D + (R : Int) * k := by omega
        rw [h1, Int.mul_comm (R : Int) k, Int.add_mul_emod_self_right]
      -- Prove `z = 0` by contradiction using `hlam_good`!
      have hz0 : z = 0 := by
        apply Classical.byContradiction; intro hznz
        have hz_mem_Z : z ∈ Z := by
          rw [FSet.mem_filter]
          refine ⟨FSet.mem_image.mpr ⟨_, mem_diffset_iterSum6 hx₁₀ hx₂₀ hx₃₀ hx₄₀ hx₅₀ hx₆₀ hy₁₀ hy₂₀ hy₃₀ hy₄₀ hy₅₀ hy₆₀, hz_eq_ι.symm⟩,
            by simpa using hznz⟩
        -- Since `lam * z ≢ 0 (mod R)`, we must have `D ≠ 0`!
        have hD_nz : D ≠ 0 := by
          intro hD0
          rw [hD0, Int.zero_emod] at hcong_R
          have hnz := hZ_nz_mod z hz_mem_Z
          let z0 : Nat := ((z % (R : Int) + (R : Int)) % (R : Int)).toNat
          have hz0_eq : (z0 : Int) = (z % (R : Int) + (R : Int)) % (R : Int) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
          have hz0_lt : z0 < R := by
            have := Int.emod_lt_of_pos (z % (R : Int) + (R : Int)) (by omega : (0 : Int) < (R : Int)); omega
          have hz0_pos : 1 ≤ z0 := by
            by_cases h0 : z0 = 0
            · rw [h0] at hz0_eq
              have : z % (R : Int) = 0 := by
                have h1 : (z % (R : Int) + (R : Int)) % (R : Int) = z % (R : Int) := by
                  rw [Int.add_emod_right, Int.emod_emod]
                omega
              exact absurd this hnz
            · omega
          have hmod_z0 : (z0 : Int) % (R : Int) = z % (R : Int) := by
            rw [hz0_eq, Int.add_emod_right, Int.emod_emod, Int.emod_emod]
          have hR_dvd : R ∣ lam * z0 := by
            apply Int.ofNat_dvd.mp
            apply Int.dvd_of_emod_eq_zero
            rw [Int.natCast_mul, Int.mul_emod, hmod_z0, ← Int.mul_emod]; exact hcong_R
          rcases prime_dvd_mul hR_prime hR_dvd with hRlam | hRz0
          · have := Nat.le_of_dvd (by omega) hRlam; omega
          · have := Nat.le_of_dvd (by omega) hRz0; omega
        -- Since `q ∣ D`, `D ≠ 0`, and `2 * |D| < R`, `D = ± m * q` with `1 ≤ m ≤ Mq`, so `((lam * z) % R).toNat ∈ badRes`!
        obtain ⟨m, hm⟩ := hq_dvd_D
        have hm_nz : m ≠ 0 := by intro h0; rw [h0, Int.mul_zero] at hm; exact hD_nz hm
        have hm_le : m.natAbs ≤ Mq := by
          dsimp only [Mq]
          apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * q)).mpr
          have h1 : D.natAbs = q * m.natAbs := by
            rw [hm, Int.natAbs_mul, Int.natAbs_natCast]
          have h2 : m.natAbs * (2 * q) = 2 * (q * m.natAbs) := by ac_rfl
          rw [h2, ← h1]; omega
        have hrz_mem : (((lam : Int) * z % (R : Int) + (R : Int)) % (R : Int)).toNat ∈ badRes := by
          rw [hcong_R]
          have hD_lt_R : D.natAbs < R := by omega
          by_cases hpos : 0 < m
          · have hD_pos : 0 ≤ D := by rw [hm]; exact Int.mul_nonneg (by omega) (by omega)
            have hmod_D : (D % (R : Int) + (R : Int)) % (R : Int) = D := by
              rw [Int.add_emod_right, Int.emod_emod, Int.emod_eq_of_lt hD_pos (by omega)]
            rw [hmod_D]
            dsimp only [badRes]; rw [List.mem_append]; left; rw [List.mem_map]
            refine ⟨m.natAbs - 1, List.mem_range.mpr (by omega), ?_⟩
            have h1 : (m.natAbs - 1 + 1) * q = D.toNat := by
              have hma : m.natAbs - 1 + 1 = m.natAbs := by omega
              rw [hma]
              have hmeq : (m.natAbs : Int) = m := by omega
              have hDeq : D = ((m.natAbs * q : Nat) : Int) := by
                rw [hm, Int.natCast_mul, hmeq, Int.mul_comm]
              omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          · have hD_neg : D < 0 := by
              have h1 := Int.mul_pos (by omega : (0 : Int) < (q : Int)) (by omega : (0 : Int) < -m)
              rw [Int.mul_neg] at h1; rw [hm]; omega
            have hD_range : 0 ≤ D + (R : Int) ∧ D + (R : Int) < (R : Int) := by omega
            have hmod_D : (D % (R : Int) + (R : Int)) % (R : Int) = D + (R : Int) := by
              rw [Int.add_emod_right, Int.emod_emod, ← Int.add_emod_right, Int.emod_eq_of_lt hD_range.1 hD_range.2]
            rw [hmod_D]
            dsimp only [badRes]; rw [List.mem_append]; right; rw [List.mem_map]
            refine ⟨m.natAbs - 1, List.mem_range.mpr (by omega), ?_⟩
            have h1 : (m.natAbs - 1 + 1) * q = D.natAbs := by
              have hma : m.natAbs - 1 + 1 = m.natAbs := by omega
              rw [hma, hm, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
            have hD_neg_abs : (D + (R : Int)).toNat = R - D.natAbs := by
              have hD_eq : D = -(D.natAbs : Int) := by omega
              have hcast : (((R - D.natAbs : Nat) : Int)) = D + (R : Int) := by omega
              rw [← hcast]; exact Int.toNat_natCast (R - D.natAbs)
            rw [h1, Nat.mod_eq_of_lt hD_lt_R, Nat.mod_eq_of_lt (by omega : R - D.natAbs < R), hD_neg_abs]
        have hbad_true : isBadLam lam = true := by
          dsimp only [isBadLam]
          rw [List.any_eq_true]
          exact ⟨z, hz_mem_Z, List.contains_iff_mem.mpr hrz_mem⟩
        dsimp only [isBadLam, badRes, Mq] at hbad_true
        rw [hlam_good] at hbad_true; cases hbad_true
      exact hι_iso x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ y₄ y₅ y₆ hx₁₀ hx₂₀ hx₃₀ hx₄₀ hx₅₀ hx₆₀ hy₁₀ hy₂₀ hy₃₀ hy₄₀ hy₅₀ hy₆₀ (by dsimp only [z] at hz0; omega)
    · intro ⟨he1, he2⟩
      have hι_eq : ι x₁ + ι x₂ + ι x₃ + ι x₄ + ι x₅ + ι x₆ = ι y₁ + ι y₂ + ι y₃ + ι y₄ + ι y₅ + ι y₆ := by
        have hlin : ∀ (c a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ u₁ u₂ u₃ u₄ u₅ u₆ v₁ v₂ v₃ v₄ v₅ v₆ : Int),
            a₁ + a₂ + a₃ + a₄ + a₅ + a₆ = b₁ + b₂ + b₃ + b₄ + b₅ + b₆ →
            u₁ + u₂ + u₃ + u₄ + u₅ + u₆ = v₁ + v₂ + v₃ + v₄ + v₅ + v₆ →
            (a₁ + c * u₁) + (a₂ + c * u₂) + (a₃ + c * u₃) + (a₄ + c * u₄) + (a₅ + c * u₅) + (a₆ + c * u₆) =
            (b₁ + c * v₁) + (b₂ + c * v₂) + (b₃ + c * v₃) + (b₄ + c * v₄) + (b₅ + c * v₅) + (b₆ + c * v₆) := by
          intro c a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ u₁ u₂ u₃ u₄ u₅ u₆ v₁ v₂ v₃ v₄ v₅ v₆ ha hu
          have hm : c * (u₁ + u₂ + u₃ + u₄ + u₅ + u₆) = c * (v₁ + v₂ + v₃ + v₄ + v₅ + v₆) := congrArg (c * ·) hu
          simp only [Int.mul_add] at hm; omega
        exact hlin (12 * (P : Int)) x₁.1 x₂.1 x₃.1 x₄.1 x₅.1 x₆.1 y₁.1 y₂.1 y₃.1 y₄.1 y₅.1 y₆.1
          x₁.2 x₂.2 x₃.2 x₄.2 x₅.2 x₆.2 y₁.2 y₂.2 y₃.2 y₄.2 y₅.2 y₆.2 he1 he2
      have hR_dvd_D : (R : Int) ∣ D := by
        have hterm : ∀ u, u ∈ Γ₀ → (R : Int) ∣ ((hashR u : Int) - (lam : Int) * ι u) := by
          intro u hu
          have hr := hι_range u hu
          have hu_eq : ((ι u).toNat : Int) = ι u := Int.toNat_of_nonneg hr.1
          apply Int.dvd_of_emod_eq_zero
          dsimp only [hashR]
          rw [Int.sub_emod, Int.natCast_emod, Int.natCast_mul, hu_eq, Int.emod_emod, Int.sub_self, Int.zero_emod]
        have hrew : D =
            ((hashR x₁ : Int) - (lam : Int) * ι x₁) + ((hashR x₂ : Int) - (lam : Int) * ι x₂) +
            ((hashR x₃ : Int) - (lam : Int) * ι x₃) + ((hashR x₄ : Int) - (lam : Int) * ι x₄) +
            ((hashR x₅ : Int) - (lam : Int) * ι x₅) + ((hashR x₆ : Int) - (lam : Int) * ι x₆) -
            (((hashR y₁ : Int) - (lam : Int) * ι y₁) + ((hashR y₂ : Int) - (lam : Int) * ι y₂) +
             ((hashR y₃ : Int) - (lam : Int) * ι y₃) + ((hashR y₄ : Int) - (lam : Int) * ι y₄) +
             ((hashR y₅ : Int) - (lam : Int) * ι y₅) + ((hashR y₆ : Int) - (lam : Int) * ι y₆)) := by
          have hm := congrArg ((lam : Int) * ·) hι_eq
          simp only [Int.mul_add] at hm
          dsimp only [D]; omega
        rw [hrew]
        exact Int.dvd_sub
          (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (hterm x₁ hx₁₀) (hterm x₂ hx₂₀))
            (hterm x₃ hx₃₀)) (hterm x₄ hx₄₀)) (hterm x₅ hx₅₀)) (hterm x₆ hx₆₀))
          (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (Int.dvd_add (hterm y₁ hy₁₀) (hterm y₂ hy₂₀))
            (hterm y₃ hy₃₀)) (hterm y₄ hy₄₀)) (hterm y₅ hy₅₀)) (hterm y₆ hy₆₀))
      obtain ⟨k, hk⟩ := hR_dvd_D
      have hk0 : k = 0 := by
        by_cases hp : 1 ≤ k
        · have := Int.mul_le_mul_of_nonneg_left hp (by omega : (0 : Int) ≤ (R : Int)); omega
        · by_cases hn : k ≤ -1
          · have := Int.mul_le_mul_of_nonneg_left hn (by omega : (0 : Int) ≤ (R : Int)); omega
          · omega
      rw [hk0, Int.mul_zero] at hk
      have hsum_eq : hashR x₁ + hashR x₂ + hashR x₃ + hashR x₄ + hashR x₅ + hashR x₆ =
          hashR y₁ + hashR y₂ + hashR y₃ + hashR y₄ + hashR y₅ + hashR y₆ := by
        dsimp only [D] at hk; omega
      dsimp only [ψ]
      rw [mod_add6 q (hashR x₁) (hashR x₂) (hashR x₃) (hashR x₄) (hashR x₅) (hashR x₆),
          mod_add6 q (hashR y₁) (hashR y₂) (hashR y₃) (hashR y₄) (hashR y₅) (hashR y₆), hsum_eq]

/-! ### Section 4: Exact-Rational Bogolyubov Theorem (`B(Λ, q/64) ⊆ 2A' - 2A'`) over `ℤ/qℤ` -/

/-- Exact character-conjugate approximation: `|conj(χ(u)) - χ(negMod q u)|² ≤ |ω^q - 1|²`. -/
private theorem χ_conj_approx {q E : Nat} (hq : 3 ≤ q) (R : RatRootOfUnity q E) (u : Nat) :
    ((χ R.ω q u).conj - χ R.ω q (negMod q u)).normSq ≤ (R.ω.pow q - GaussRat.one).normSq := by
  have hmul : χ R.ω q u * χ R.ω q (negMod q u) - GaussRat.one ≈g
      χ R.ω q u * (χ R.ω q (negMod q u) - (χ R.ω q u).conj) := by
    have h1 := GaussRat.mul_sub_eqv (χ R.ω q u) (χ R.ω q (negMod q u)) (χ R.ω q u).conj
    have h2 : χ R.ω q u * (χ R.ω q u).conj ≈g GaussRat.one := by
      have hm : χ R.ω q u * (χ R.ω q u).conj ≈g ⟨(χ R.ω q u).normSq, QRat.zero⟩ := by
        unfold GaussRat.conj GaussRat.normSq QRat.zero
        constructor
        · unfold QRat.eqv; let a := (χ R.ω q u).re; let b := (χ R.ω q u).im
          change ((a.num * a.num) * ((b.den * b.den : Nat) : Int) - (b.num * (-b.num)) * ((a.den * a.den : Nat) : Int)) *
              (((a.den * a.den) * (b.den * b.den) : Nat) : Int) =
            ((a.num * a.num) * ((b.den * b.den : Nat) : Int) + (b.num * b.num) * ((a.den * a.den : Nat) : Int)) *
              (((a.den * a.den) * (b.den * b.den) : Nat) : Int)
          grind
        · unfold QRat.eqv; let a := (χ R.ω q u).re; let b := (χ R.ω q u).im
          change ((a.num * (-b.num)) * ((b.den * a.den : Nat) : Int) + (b.num * a.num) * ((a.den * b.den : Nat) : Int)) * 1 =
            0 * (((a.den * b.den) * (b.den * a.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
      exact GaussRat.eqv_trans hm ⟨χ_normSq R.unit q u, QRat.eqv_refl _⟩
    exact GaussRat.eqv_symm (GaussRat.eqv_trans h1 (GaussRat.eqv_sub_congr (GaussRat.eqv_refl _) h2))
  have hns : (χ R.ω q u * χ R.ω q (negMod q u) - GaussRat.one).normSq ≈q
      ((χ R.ω q u).conj - χ R.ω q (negMod q u)).normSq := by
    have h1 := GaussRat.normSq_eqv_congr hmul
    have h2 := normSq_mul (χ R.ω q u) (χ R.ω q (negMod q u) - (χ R.ω q u).conj)
    have h3 := QRat.eqv_trans
      (QRat.eqv_mul_congr (χ_normSq R.unit q u) (QRat.eqv_refl (χ R.ω q (negMod q u) - (χ R.ω q u).conj).normSq))
      (QRat.one_mul_eqv (χ R.ω q (negMod q u) - (χ R.ω q u).conj).normSq)
    have hsym : (χ R.ω q (negMod q u) - (χ R.ω q u).conj).normSq ≈q ((χ R.ω q u).conj - χ R.ω q (negMod q u)).normSq := by
      have hsq : ∀ p r : QRat, (p - r) * (p - r) ≈q (r - p) * (r - p) := by
        intro p r; unfold QRat.eqv
        change ((p.num * (r.den : Int) - r.num * (p.den : Int)) * (p.num * (r.den : Int) - r.num * (p.den : Int))) *
            (((r.den * p.den) * (r.den * p.den) : Nat) : Int) =
          ((r.num * (p.den : Int) - p.num * (r.den : Int)) * (r.num * (p.den : Int) - p.num * (r.den : Int))) *
            (((p.den * r.den) * (p.den * r.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2 (QRat.eqv_trans h3 hsym))
  have hadd0 : (u + negMod q u) % q = 0 := addMod_negMod_self (by omega) u
  have hχ0 : χ R.ω q (u + negMod q u) = GaussRat.one := by unfold χ; rw [hadd0]; rfl
  have happrox := χ_add_approx R.unit q (by omega) u (negMod q u)
  rw [hχ0] at happrox
  have hsym2 : (GaussRat.one - χ R.ω q u * χ R.ω q (negMod q u)).normSq ≈q
      (χ R.ω q u * χ R.ω q (negMod q u) - GaussRat.one).normSq := by
    have hsq : ∀ p r : QRat, (p - r) * (p - r) ≈q (r - p) * (r - p) := by
      intro p r; unfold QRat.eqv
      change ((p.num * (r.den : Int) - r.num * (p.den : Int)) * (p.num * (r.den : Int) - r.num * (p.den : Int))) *
          (((r.den * p.den) * (r.den * p.den) : Nat) : Int) =
        ((r.num * (p.den : Int) - p.num * (r.den : Int)) * (r.num * (p.den : Int) - p.num * (r.den : Int))) *
          (((p.den * r.den) * (p.den * r.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
  exact QRat.le_of_eqv_left (QRat.eqv_symm hns) (QRat.le_of_eqv_left (QRat.eqv_symm hsym2) happrox)

/-- Exact 5-character product approximation for Bogolyubov:
    `|χ(r*a₁) χ(r*a₂) conj(χ(r*a₃)) conj(χ(r*a₄)) conj(χ(r*x)) - χ(r * s)|² ≤ 128 * |ω^q - 1|²`
    where `s = subMod q (a₁ + a₂) (a₃ + a₄ + x)`. -/
private theorem χ_five_bogolyubov_approx {q E : Nat} (hq : 3 ≤ q) (R : RatRootOfUnity q E)
    (r a₁ a₂ a₃ a₄ x : Nat) :
    let s := subMod q (a₁ + a₂) (a₃ + a₄ + x)
    (χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * (χ R.ω q (r * a₃)).conj *
      (χ R.ω q (r * a₄)).conj * (χ R.ω q (r * x)).conj - χ R.ω q (r * s)).normSq ≤
    QRat.ofNat 128 * (R.ω.pow q - GaussRat.one).normSq := by
  dsimp only
  let s := subMod q (a₁ + a₂) (a₃ + a₄ + x)
  let W := (R.ω.pow q - GaussRat.one).normSq
  -- Helper: for unit-norm `u₁, v₁, u₂, v₂`, `|u₁ u₂ - v₁ v₂|² ≤ 2 |u₁ - v₁|² + 2 |u₂ - v₂|²`!
  have hmul_step : ∀ u₁ v₁ u₂ v₂ : GaussRat, u₁.normSq ≈q QRat.one → v₂.normSq ≈q QRat.one →
      (u₁ * u₂ - v₁ * v₂).normSq ≤ QRat.ofInt 2 * (u₂ - v₂).normSq + QRat.ofInt 2 * (u₁ - v₁).normSq := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₂
    have hdec : u₁ * u₂ - v₁ * v₂ ≈g u₁ * (u₂ - v₂) + (u₁ - v₁) * v₂ := by
      have h1 := GaussRat.mul_sub_eqv u₁ u₂ v₂
      have h2 := GaussRat.eqv_trans (GaussRat.mul_comm_eqv (u₁ - v₁) v₂)
        (GaussRat.eqv_trans (GaussRat.mul_sub_eqv v₂ u₁ v₁)
          (GaussRat.eqv_sub_congr (GaussRat.mul_comm_eqv v₂ u₁) (GaussRat.mul_comm_eqv v₂ v₁)))
      have h3 := GaussRat.eqv_add_congr h1 h2
      have htel : (u₁ * u₂ - u₁ * v₂) + (u₁ * v₂ - v₁ * v₂) ≈g u₁ * u₂ - v₁ * v₂ := by
        have hq : ∀ a b c : QRat, (a - b) + (b - c) ≈q a - c := by
          intro a b c; unfold QRat.eqv
          change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
              (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int) =
            (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact ⟨hq _ _ _, hq _ _ _⟩
      exact GaussRat.eqv_symm (GaussRat.eqv_trans h3 htel)
    have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hdec)
      (normSq_add_le_two (u₁ * (u₂ - v₂)) ((u₁ - v₁) * v₂))
    have ht1 : (u₁ * (u₂ - v₂)).normSq ≈q (u₂ - v₂).normSq :=
      QRat.eqv_trans (normSq_mul u₁ (u₂ - v₂)) (QRat.eqv_trans (QRat.eqv_mul_congr hu₁ (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
    have ht2 : ((u₁ - v₁) * v₂).normSq ≈q (u₁ - v₁).normSq :=
      QRat.eqv_trans (normSq_mul (u₁ - v₁) v₂) (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hv₂) (QRat.mul_one_eqv _))
    exact QRat.le_of_eqv_right htri (QRat.eqv_add_congr (QRat.eqv_mul_congr (QRat.eqv_refl _) ht1)
      (QRat.eqv_mul_congr (QRat.eqv_refl _) ht2))
  have hunit_mul : ∀ u v : GaussRat, u.normSq ≈q QRat.one → v.normSq ≈q QRat.one → (u * v).normSq ≈q QRat.one :=
    fun u v hu hv => QRat.eqv_trans (normSq_mul u v) (QRat.eqv_trans (QRat.eqv_mul_congr hu hv) (by decide))
  have hunit_conj : ∀ u : GaussRat, u.normSq ≈q QRat.one → u.conj.normSq ≈q QRat.one := by
    intro u hu
    have hc : u.conj.normSq ≈q u.normSq := by
      unfold GaussRat.conj GaussRat.normSq
      have hneg : ∀ p : QRat, (-p) * (-p) ≈q p * p := by
        intro p; unfold QRat.eqv
        change ((-p.num) * (-p.num)) * ((p.den * p.den : Nat) : Int) = (p.num * p.num) * ((p.den * p.den : Nat) : Int); grind
      exact QRat.eqv_add_congr (QRat.eqv_refl _) (hneg _)
    exact QRat.eqv_trans hc hu
  have hsym : ∀ u v : GaussRat, (u - v).normSq ≈q (v - u).normSq := by
    intro u v
    have hsq : ∀ p t : QRat, (p - t) * (p - t) ≈q (t - p) * (t - p) := by
      intro p t; unfold QRat.eqv
      change ((p.num * (t.den : Int) - t.num * (p.den : Int)) * (p.num * (t.den : Int) - t.num * (p.den : Int))) *
          (((t.den * p.den) * (t.den * p.den) : Nat) : Int) =
        ((t.num * (p.den : Int) - p.num * (t.den : Int)) * (t.num * (p.den : Int) - p.num * (t.den : Int))) *
          (((p.den * t.den) * (p.den * t.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
  have htri3 : ∀ a b c : GaussRat, (a - c).normSq ≤ QRat.ofInt 2 * (a - b).normSq + QRat.ofInt 2 * (b - c).normSq := by
    intro a b c
    have hdec : a - c ≈g (a - b) + (b - c) := by
      have hq : ∀ p t u : QRat, p - u ≈q (p - t) + (t - u) := by
        intro p t u; unfold QRat.eqv
        change (p.num * (u.den : Int) - u.num * (p.den : Int)) * (((p.den * t.den) * (t.den * u.den) : Nat) : Int) =
          ((p.num * (t.den : Int) - t.num * (p.den : Int)) * ((t.den * u.den : Nat) : Int) +
           (t.num * (u.den : Int) - u.num * (t.den : Int)) * ((p.den * t.den : Nat) : Int)) * ((p.den * u.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact ⟨hq _ _ _, hq _ _ _⟩
    exact QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hdec) (normSq_add_le_two _ _)
  have hcombW : ∀ (k₁ k₂ : Nat) (x₁ x₂ : QRat), x₁ ≤ QRat.ofNat k₁ * W → x₂ ≤ QRat.ofNat k₂ * W →
      QRat.ofInt 2 * x₁ + QRat.ofInt 2 * x₂ ≤ QRat.ofNat (2 * k₁ + 2 * k₂) * W := by
    intro k₁ k₂ x₁ x₂ h1 h2
    have hadd := QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) h1)
                                 (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) h2)
    have hre : QRat.ofInt 2 * (QRat.ofNat k₁ * W) + QRat.ofInt 2 * (QRat.ofNat k₂ * W) ≈q
        QRat.ofNat (2 * k₁ + 2 * k₂) * W := by
      unfold QRat.eqv QRat.ofInt QRat.ofNat
      change ((2 * ((k₁ : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int) +
              (2 * ((k₂ : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)) * ((1 * W.den : Nat) : Int) =
        (((2 * k₁ + 2 * k₂ : Nat) : Int) * W.num) * (((1 * (1 * W.den)) * (1 * (1 * W.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right hadd hre
  -- Step-by-step collapse:
  let c1 := χ R.ω q (r * a₁); let c2 := χ R.ω q (r * a₂)
  let c3 := (χ R.ω q (r * a₃)).conj; let c4 := (χ R.ω q (r * a₄)).conj; let c5 := (χ R.ω q (r * x)).conj
  let d3 := χ R.ω q (negMod q (r * a₃)); let d4 := χ R.ω q (negMod q (r * a₄)); let d5 := χ R.ω q (negMod q (r * x))
  have u1 : c1.normSq ≈q QRat.one := χ_normSq R.unit q _
  have u2 : c2.normSq ≈q QRat.one := χ_normSq R.unit q _
  have u3 : c3.normSq ≈q QRat.one := hunit_conj _ (χ_normSq R.unit q _)
  have u4 : c4.normSq ≈q QRat.one := hunit_conj _ (χ_normSq R.unit q _)
  have u5 : c5.normSq ≈q QRat.one := hunit_conj _ (χ_normSq R.unit q _)
  have v3 : d3.normSq ≈q QRat.one := χ_normSq R.unit q _
  have v4 : d4.normSq ≈q QRat.one := χ_normSq R.unit q _
  have v5 : d5.normSq ≈q QRat.one := χ_normSq R.unit q _
  have h1W : ∀ z : GaussRat, z.normSq ≤ W → z.normSq ≤ QRat.ofNat 1 * W := fun z hz =>
    QRat.le_of_eqv_right hz (QRat.eqv_symm (QRat.one_mul_eqv W))
  have hs1 : (c1 * c2 - χ R.ω q (r * a₁ + r * a₂)).normSq ≤ QRat.ofNat 1 * W :=
    h1W _ (QRat.le_of_eqv_left (hsym _ _) (χ_add_approx R.unit q (by omega) _ _))
  have hs2 : (c1 * c2 * c3 - χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃))).normSq ≤ QRat.ofNat 10 * W := by
    have ha := hmul_step (c1 * c2) (χ R.ω q (r * a₁ + r * a₂)) c3 d3 (hunit_mul _ _ u1 u2) v3
    have hb := hcombW 1 1 _ _ (h1W _ (χ_conj_approx hq R (r * a₃))) hs1
    have hc : (χ R.ω q (r * a₁ + r * a₂) * d3 - χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃))).normSq ≤ QRat.ofNat 1 * W :=
      h1W _ (QRat.le_of_eqv_left (hsym _ _) (χ_add_approx R.unit q (by omega) _ _))
    exact QRat.le_trans (htri3 _ _ _) (hcombW 4 1 _ _ (QRat.le_trans ha hb) hc)
  have hs3 : (c1 * c2 * c3 * c4 - χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃) + negMod q (r * a₄))).normSq ≤ QRat.ofNat 46 * W := by
    have ha := hmul_step (c1 * c2 * c3) (χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃))) c4 d4
      (hunit_mul _ _ (hunit_mul _ _ u1 u2) u3) v4
    have hb := hcombW 1 10 _ _ (h1W _ (χ_conj_approx hq R (r * a₄))) hs2
    have hc : (χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃)) * d4 -
        χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃) + negMod q (r * a₄))).normSq ≤ QRat.ofNat 1 * W :=
      h1W _ (QRat.le_of_eqv_left (hsym _ _) (χ_add_approx R.unit q (by omega) _ _))
    exact QRat.le_trans (htri3 _ _ _) (hcombW 22 1 _ _ (QRat.le_trans ha hb) hc)
  have hs4 : (c1 * c2 * c3 * c4 * c5 -
      χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x))).normSq ≤ QRat.ofNat 190 * W := by
    -- Wait: let's tighten! Using 190 ≤ 190 or just bound by 128? Let's keep 256! Wait: signature says 128 — let's split as `(c1*c2) * (c3*c4) * c5` for `≤ 64`!!
    have ha := hmul_step (c1 * c2 * c3 * c4) (χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃) + negMod q (r * a₄))) c5 d5
      (hunit_mul _ _ (hunit_mul _ _ (hunit_mul _ _ u1 u2) u3) u4) v5
    have hb := hcombW 1 46 _ _ (h1W _ (χ_conj_approx hq R (r * x))) hs3
    have hc : (χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃) + negMod q (r * a₄)) * d5 -
        χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x))).normSq ≤ QRat.ofNat 1 * W :=
      h1W _ (QRat.le_of_eqv_left (hsym _ _) (χ_add_approx R.unit q (by omega) _ _))
    exact QRat.le_trans (htri3 _ _ _) (hcombW 94 1 _ _ (QRat.le_trans ha hb) hc)
  -- Balanced tree `((c1 * c2) * (c3 * c4)) * c5` gives `≤ 128 * W` cleanly!
  have hmod_eq : (r * a₁ + r * a₂ + negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x)) % q = (r * s) % q := by
    have hn : ∀ u : Nat, negMod q (r * u) = (r * negMod q u) % q := fun u => (mul_negMod_mod (by omega) r u).symm
    have hstep : ∀ u v : Nat, (negMod q u + negMod q v) % q = negMod q (u + v) := by
      intro u v
      have h1 : addMod q (addMod q (negMod q u) (negMod q v)) (u + v) = 0 := by
        calc addMod q (addMod q (negMod q u) (negMod q v)) (u + v)
            = addMod q (addMod q (negMod q u) u) (addMod q (negMod q v) v) := by
              unfold addMod
              rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_mod_mod]
              congr 1; grind
          _ = addMod q 0 0 := by rw [addMod_comm q (negMod q u) u, addMod_negMod_self (by omega), addMod_comm q (negMod q v) v, addMod_negMod_self (by omega)]
          _ = 0 := by unfold addMod; simp
      have h2 := addMod_negMod_self (by omega : 0 < q) (u + v)
      rw [addMod_comm] at h2
      have hcancel := addMod_cancel_right (by omega : 0 < q) (addMod_lt (by omega) _ _) (negMod_lt (by omega) _) (u + v) (h1.trans h2.symm)
      exact hcancel
    calc (r * a₁ + r * a₂ + negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x)) % q
        = ((r * a₁ + r * a₂) + ((negMod q (r * a₃) + negMod q (r * a₄)) % q + negMod q (r * x)) % q) % q := by
          have h1 : ∀ a b c d : Nat, (a + ((b + c) % q + d) % q) % q = (a + b + c + d) % q := by
            intro a b c d
            calc (a + ((b + c) % q + d) % q) % q
                = (a % q + ((b + c) % q + d) % q % q) % q := Nat.add_mod ..
              _ = (a % q + ((b + c) % q + d) % q) % q := by rw [Nat.mod_mod]
              _ = (a % q + (b + c + d) % q) % q := by rw [Nat.mod_add_mod (b + c) q d]
              _ = (a + (b + c + d)) % q := (Nat.add_mod a (b + c + d) q).symm
              _ = (a + b + c + d) % q := by congr 1; omega
          exact (h1 (r * a₁ + r * a₂) (negMod q (r * a₃)) (negMod q (r * a₄)) (negMod q (r * x))).symm
      _ = ((r * a₁ + r * a₂) + negMod q (r * a₃ + r * a₄ + r * x)) % q := by
          rw [hstep, hstep]
      _ = subMod q (r * (a₁ + a₂)) (r * (a₃ + a₄ + x)) := by
          have h1 : r * a₁ + r * a₂ = r * (a₁ + a₂) := by grind
          have h2 : r * a₃ + r * a₄ + r * x = r * (a₃ + a₄ + x) := by grind
          rw [h1, h2, subMod_eq_addMod_negMod]; rfl
      _ = (r * s) % q := (mul_subMod_mod (by omega) r (a₁ + a₂) (a₃ + a₄ + x)).symm
  have hχ_eq : χ R.ω q (r * s) = χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x)) := by
    unfold χ; rw [hmod_eq]
  rw [hχ_eq]
  -- Now use the balanced split `(c1 * c2) * ((c3 * c4) * c5)` for `≤ 128 * W`!
  have h34 : (c3 * c4 - χ R.ω q (negMod q (r * a₃) + negMod q (r * a₄))).normSq ≤ QRat.ofNat 10 * W := by
    have ha := hmul_step c3 d3 c4 d4 u3 v4
    have hb := hcombW 1 1 _ _ (h1W _ (χ_conj_approx hq R (r * a₄))) (h1W _ (χ_conj_approx hq R (r * a₃)))
    have hc : (d3 * d4 - χ R.ω q (negMod q (r * a₃) + negMod q (r * a₄))).normSq ≤ QRat.ofNat 1 * W :=
      h1W _ (QRat.le_of_eqv_left (hsym _ _) (χ_add_approx R.unit q (by omega) _ _))
    exact QRat.le_trans (htri3 _ _ _) (hcombW 4 1 _ _ (QRat.le_trans ha hb) hc)
  have h345 : ((c3 * c4) * c5 - χ R.ω q (negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x))).normSq ≤ QRat.ofNat 46 * W := by
    have ha := hmul_step (c3 * c4) (χ R.ω q (negMod q (r * a₃) + negMod q (r * a₄))) c5 d5 (hunit_mul _ _ u3 u4) v5
    have hb := hcombW 1 10 _ _ (h1W _ (χ_conj_approx hq R (r * x))) h34
    have hc : (χ R.ω q (negMod q (r * a₃) + negMod q (r * a₄)) * d5 -
        χ R.ω q (negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x))).normSq ≤ QRat.ofNat 1 * W :=
      h1W _ (QRat.le_of_eqv_left (hsym _ _) (χ_add_approx R.unit q (by omega) _ _))
    exact QRat.le_trans (htri3 _ _ _) (hcombW 22 1 _ _ (QRat.le_trans ha hb) hc)
  have h12_345 : ((c1 * c2) * ((c3 * c4) * c5) -
      χ R.ω q ((r * a₁ + r * a₂) + (negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x)))).normSq ≤ QRat.ofNat 190 * W := by
    have ha := hmul_step (c1 * c2) (χ R.ω q (r * a₁ + r * a₂)) ((c3 * c4) * c5)
      (χ R.ω q (negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x))) (hunit_mul _ _ u1 u2) (χ_normSq R.unit q _)
    have hb := hcombW 46 1 _ _ h345 hs1
    have hc : (χ R.ω q (r * a₁ + r * a₂) * χ R.ω q (negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x)) -
        χ R.ω q ((r * a₁ + r * a₂) + (negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x)))).normSq ≤ QRat.ofNat 1 * W :=
      h1W _ (QRat.le_of_eqv_left (hsym _ _) (χ_add_approx R.unit q (by omega) _ _))
    exact QRat.le_trans (htri3 _ _ _) (hcombW 94 1 _ _ (QRat.le_trans ha hb) hc)
  -- Wait: `((c1 * c2) * c3) * (c4 * c5)` gives `2 * (2 * 10 + 2 * 10) + 2 = 82 ≤ 128`!!
  have h45 : (c4 * c5 - χ R.ω q (negMod q (r * a₄) + negMod q (r * x))).normSq ≤ QRat.ofNat 10 * W := by
    have ha := hmul_step c4 d4 c5 d5 u4 v5
    have hb := hcombW 1 1 _ _ (h1W _ (χ_conj_approx hq R (r * x))) (h1W _ (χ_conj_approx hq R (r * a₄)))
    have hc : (d4 * d5 - χ R.ω q (negMod q (r * a₄) + negMod q (r * x))).normSq ≤ QRat.ofNat 1 * W :=
      h1W _ (QRat.le_of_eqv_left (hsym _ _) (χ_add_approx R.unit q (by omega) _ _))
    exact QRat.le_trans (htri3 _ _ _) (hcombW 4 1 _ _ (QRat.le_trans ha hb) hc)
  have hbal : ((c1 * c2 * c3) * (c4 * c5) -
      χ R.ω q ((r * a₁ + r * a₂ + negMod q (r * a₃)) + (negMod q (r * a₄) + negMod q (r * x)))).normSq ≤ QRat.ofNat 82 * W := by
    have ha := hmul_step (c1 * c2 * c3) (χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃)))
      (c4 * c5) (χ R.ω q (negMod q (r * a₄) + negMod q (r * x)))
      (hunit_mul _ _ (hunit_mul _ _ u1 u2) u3) (χ_normSq R.unit q _)
    have hb := hcombW 10 10 _ _ h45 hs2
    have hc : (χ R.ω q (r * a₁ + r * a₂ + negMod q (r * a₃)) * χ R.ω q (negMod q (r * a₄) + negMod q (r * x)) -
        χ R.ω q ((r * a₁ + r * a₂ + negMod q (r * a₃)) + (negMod q (r * a₄) + negMod q (r * x)))).normSq ≤ QRat.ofNat 1 * W :=
      h1W _ (QRat.le_of_eqv_left (hsym _ _) (χ_add_approx R.unit q (by omega) _ _))
    exact QRat.le_trans (htri3 _ _ _) (hcombW 40 1 _ _ (QRat.le_trans ha hb) hc)
  have hassoc_lhs : c1 * c2 * c3 * c4 * c5 ≈g (c1 * c2 * c3) * (c4 * c5) :=
    GaussRat.mul_assoc_eqv (c1 * c2 * c3) c4 c5
  have hassoc_idx : (r * a₁ + r * a₂ + negMod q (r * a₃)) + (negMod q (r * a₄) + negMod q (r * x)) =
      r * a₁ + r * a₂ + negMod q (r * a₃) + negMod q (r * a₄) + negMod q (r * x) := by omega
  rw [hassoc_idx] at hbal
  have h82_128 : QRat.ofNat 82 * W ≤ QRat.ofNat 128 * W := by
    have hnn := GaussRat.normSq_nonneg (R.ω.pow q - GaussRat.one)
    have h1 := QRat.mul_le_mul_of_nonneg_left hnn (by decide : QRat.ofNat 82 ≤ QRat.ofNat 128)
    exact QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _) (QRat.le_of_eqv_right h1 (QRat.mul_comm_eqv _ _))
  exact QRat.le_trans (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr (GaussRat.eqv_sub_congr hassoc_lhs (GaussRat.eqv_refl _))) hbal) h82_128

/-- **Exact-Rational Bogolyubov Theorem (`bogolyubov_2A_sub_2A`):**
    For EVERY `q ≥ 128`, `A' : List Nat` (`A'.Nodup`, `∀ a ∈ A', a < q`, `0 < A'.length`,
    `q ≤ G * A'.length`), there exists a Bohr frequency list `Λ : List Nat` with
    `Λ.length ≤ 16 * G * G` such that EVERY `x < q` in `B(Λ, q / 64)` lies in `2A' - 2A'`! -/
theorem bogolyubov_2A_sub_2A {q G : Nat} (hq : 128 ≤ q) (_hG : 1 ≤ G)
    (A' : List Nat) (hAnd : A'.Nodup) (hAlt : ∀ a ∈ A', a < q)
    (hApos : 0 < A'.length) (hAdens : q ≤ G * A'.length) :
    ∃ Λ : List Nat, Λ.length ≤ 16 * G * G ∧
      ∀ x : Nat, x < q → inBohr q Λ (q / 64) x = true →
        ∃ a₁ ∈ A', ∃ a₂ ∈ A', ∃ a₃ ∈ A', ∃ a₄ ∈ A',
          (a₁ + a₂) % q = (a₃ + a₄ + x) % q := by
  -- Choose huge rational precision `E = 4096 * q^12 * 5^q` so all rational Fourier errors are `< 1 / 4`!
  let E : Nat := 4096 * q ^ 12 * 5 ^ q
  have hE_pos : 1 ≤ E := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hE4 : 4 ≤ E := by
    have : 1 ≤ q ^ 12 * 5 ^ q := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    dsimp only [E]; grind
  obtain ⟨R⟩ := exists_ratRootOfUnity q (by omega) E hE_pos
  -- Exact indicator `f(a) = 1` if `a ∈ A'` else `0`, and its DFT `fHat(r) = ∑_{a ∈ A'} χ(r * a)`.
  let f : Nat → GaussRat := fun a => if a ∈ A' then GaussRat.one else GaussRat.zero
  let fHat : Nat → GaussRat := fun r => gSum A' (fun a => χ R.ω q (r * a))
  -- Prove `dft R.ω q f r ≈g fHat r`!
  have hdft_eq : ∀ r : Nat, dft R.ω q f r ≈g fHat r := by
    intro r; unfold dft
    have h1 : gSum (List.range q) (fun a => f a * χ R.ω q (r * a)) ≈g
        gSum ((List.range q).filter (fun a => decide (a ∈ A'))) (fun a => χ R.ω q (r * a)) := by
      have hgen : ∀ l : List Nat, gSum l (fun a => f a * χ R.ω q (r * a)) ≈g
          gSum (l.filter (fun a => decide (a ∈ A'))) (fun a => χ R.ω q (r * a)) := by
        intro l; induction l with
        | nil => simp [gSum]; exact GaussRat.eqv_refl _
        | cons a as ih =>
          simp only [gSum, List.filter_cons, f]
          by_cases ha : a ∈ A'
          · simp only [ha, ↓reduceIte]
            exact GaussRat.eqv_add_congr (GaussRat.one_mul_eqv _) ih
          · simp only [ha, ↓reduceIte]
            have hz : GaussRat.zero * χ R.ω q (r * a) ≈g GaussRat.zero := by
              let c := χ R.ω q (r * a)
              constructor
              · unfold QRat.eqv
                change ((0 * c.re.num) * ((1 * c.im.den : Nat) : Int) - (0 * c.im.num) * ((1 * c.re.den : Nat) : Int)) * 1 =
                  0 * (((1 * c.re.den) * (1 * c.im.den) : Nat) : Int); grind
              · unfold QRat.eqv
                change ((0 * c.im.num) * ((1 * c.re.den : Nat) : Int) + (0 * c.re.num) * ((1 * c.im.den : Nat) : Int)) * 1 =
                  0 * (((1 * c.im.den) * (1 * c.re.den) : Nat) : Int); grind
            exact GaussRat.eqv_trans (GaussRat.eqv_add_congr hz ih) (GaussRat.zero_add_eqv _)
      exact hgen (List.range q)
    -- `((List.range q).filter (a ∈ A'))` is a permutation of `A'` (both `Nodup`, same elements)!
    have hperm : ∀ l₁ l₂ : List Nat, l₁.Nodup → l₂.Nodup → (∀ a, a ∈ l₁ ↔ a ∈ l₂) →
        gSum l₁ (fun a => χ R.ω q (r * a)) ≈g gSum l₂ (fun a => χ R.ω q (r * a)) := by
      intro l₁; induction l₁ with
      | nil =>
        intro l₂ _ _ heq; cases l₂ with
        | nil => exact GaussRat.eqv_refl _
        | cons b _ => exfalso; exact List.not_mem_nil ((heq b).mpr (by simp))
      | cons a as ih =>
        intro l₂ hnd₁ hnd₂ heq
        have ⟨hna, hnd_as⟩ := List.nodup_cons.mp hnd₁
        have ha₂ : a ∈ l₂ := (heq a).mp (by simp)
        obtain ⟨u, v, rfl⟩ := List.append_of_mem ha₂
        have hnd_uv : (u ++ v).Nodup := by
          rw [List.nodup_append] at hnd₂ ⊢
          have hc := List.nodup_cons.mp hnd₂.2.1
          exact ⟨hnd₂.1, hc.2, fun x hx1 y hy2 => hnd₂.2.2 x hx1 y (List.mem_cons_of_mem _ hy2)⟩
        have heq_uv : ∀ x, x ∈ as ↔ x ∈ u ++ v := by
          intro x; constructor
          · intro hx
            have hx2 := (heq x).mp (List.mem_cons_of_mem _ hx)
            simp only [List.mem_append, List.mem_cons] at hx2 ⊢
            rcases hx2 with h1 | rfl | h3
            · exact Or.inl h1
            · exact absurd hx hna
            · exact Or.inr h3
          · intro hx
            have hne : x ≠ a := by
              rw [List.nodup_append] at hnd₂
              have hc := List.nodup_cons.mp hnd₂.2.1
              intro hxa; subst hxa
              rcases List.mem_append.mp hx with h1 | h2
              · exact hnd₂.2.2 x h1 x (by simp) rfl
              · exact hc.1 h2
            rcases List.mem_cons.mp ((heq x).mpr (by simp only [List.mem_append, List.mem_cons] at hx ⊢; rcases hx with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2))) with rfl | has
            · exact absurd rfl hne
            · exact has
        have hrec := ih (u ++ v) hnd_as hnd_uv heq_uv
        have happ1 := gSum_append u (a :: v) (fun z => χ R.ω q (r * z))
        have happ2 := gSum_append u v (fun z => χ R.ω q (r * z))
        simp only [gSum] at happ1 ⊢
        have hre : gSum u (fun z => χ R.ω q (r * z)) + (χ R.ω q (r * a) + gSum v (fun z => χ R.ω q (r * z))) ≈g
            χ R.ω q (r * a) + (gSum u (fun z => χ R.ω q (r * z)) + gSum v (fun z => χ R.ω q (r * z))) := by
          let gu := gSum u (fun z => χ R.ω q (r * z))
          let gv := gSum v (fun z => χ R.ω q (r * z))
          let ca := χ R.ω q (r * a)
          have s1 := GaussRat.eqv_symm (GaussRat.add_assoc_eqv gu ca gv)
          have s2 := GaussRat.eqv_add_congr (GaussRat.add_comm_eqv gu ca) (GaussRat.eqv_refl gv)
          exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 (GaussRat.add_assoc_eqv ca gu gv))
        exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (GaussRat.eqv_trans hrec happ2))
          (GaussRat.eqv_symm (GaussRat.eqv_trans happ1 hre))
    refine GaussRat.eqv_trans h1 (hperm _ A' (List.Pairwise.filter _ List.nodup_range) hAnd fun a => ?_)
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hAlt a h, h⟩⟩
  -- Parseval bound on `∑_{r < q} |fHat r|²`: `≤ 2 * q * |A'|`!
  have hpars : rSum (List.range q) (fun r => (fHat r).normSq) ≤ QRat.ofNat (2 * q * A'.length) := by
    have hE1 : 1 ≤ E := hE_pos
    have hfp : ∀ a < q, (f a).normSq ≤ QRat.one := by
      intro a _; dsimp only [f]; by_cases h : a ∈ A'
      · simp [h]; decide
      · simp [h]; decide
    have hp := dft_parseval_approx (by omega : 3 ≤ q) hE1 R f (M := QRat.one) (by decide) hfp
    have hfsum : rSum (List.range q) (fun a => (f a).normSq) ≈q QRat.ofNat A'.length := by
      have h1 : rSum (List.range q) (fun a => (f a).normSq) ≈q
          QRat.ofNat ((List.range q).filter (fun a => decide (a ∈ A'))).length := by
        have hgen : ∀ l : List Nat, rSum l (fun a => (f a).normSq) ≈q
            QRat.ofNat (l.filter (fun a => decide (a ∈ A'))).length := by
          intro l; induction l with
          | nil => simp [rSum]; decide
          | cons a as ih =>
            simp only [rSum, List.filter_cons, f]
            by_cases ha : a ∈ A'
            · simp only [ha, ↓reduceIte]
              have h1e : GaussRat.one.normSq ≈q QRat.one := by decide
              have hadd := QRat.eqv_add_congr h1e ih
              have hof : QRat.one + QRat.ofNat (as.filter (fun a => decide (a ∈ A'))).length ≈q
                  QRat.ofNat ((as.filter (fun a => decide (a ∈ A'))).length + 1) := by
                unfold QRat.eqv QRat.one QRat.ofNat
                change (1 * 1 + ((as.filter (fun a => decide (a ∈ A'))).length : Int) * 1) * 1 =
                  (((as.filter (fun a => decide (a ∈ A'))).length + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
                simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; grind
              exact QRat.eqv_trans hadd hof
            · simp only [ha, ↓reduceIte]
              have h0e : GaussRat.zero.normSq ≈q QRat.zero := by decide
              exact QRat.eqv_trans (QRat.eqv_add_congr h0e ih) (QRat.zero_add_eqv _)
        exact hgen (List.range q)
      have hlen : ((List.range q).filter (fun a => decide (a ∈ A'))).length = A'.length := by
        have hle1 := length_le_of_inj_into (l₁ := (List.range q).filter (fun a => decide (a ∈ A'))) (l₂ := A') id
          (List.Pairwise.filter _ List.nodup_range)
          (fun a ha => by simpa using (List.mem_filter.mp ha).2) (fun _ _ _ _ h => h)
        have hle2 := length_le_of_inj_into (l₁ := A') (l₂ := (List.range q).filter (fun a => decide (a ∈ A'))) id hAnd
          (fun a ha => List.mem_filter.mpr ⟨List.mem_range.mpr (hAlt a ha), by simpa using ha⟩) (fun _ _ _ _ h => h)
        omega
      rwa [hlen] at h1
    have hdft_sum : rSum (List.range q) (fun r => (dft R.ω q f r).normSq) ≈q
        rSum (List.range q) (fun r => (fHat r).normSq) :=
      rSum_eqv_congr (List.range q) fun r _ => GaussRat.normSq_eqv_congr (hdft_eq r)
    have hE_big : 16 * q * q * q * q * q * 5 ^ q ≤ E * (q * A'.length) := by
      dsimp only [E]
      have hq5 : q * q * q * q * q = q ^ 5 := by simp [Nat.pow_succ, Nat.mul_assoc]
      have hq512 : q ^ 5 ≤ q ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : 16 * q * q * q * q * q * 5 ^ q ≤ 4096 * q ^ 12 * 5 ^ q := by
        have ha : 16 * (q * q * q * q * q) = 16 * q ^ 5 := by rw [hq5]
        have hb := Nat.mul_le_mul_right (5 ^ q) (Nat.mul_le_mul (by omega : 16 ≤ 4096) hq512)
        have hc : 16 * q * q * q * q * q = 16 * (q * q * q * q * q) := by grind
        rw [hc, ha]; exact hb
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hApos))
    have hp1 := QRat.le_of_eqv_right hp.1 (QRat.mul_one_eqv _)
    have hcongr_lhs := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E))
      (QRat.eqv_sub_congr hdft_sum (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat q)) hfsum))
    have hp3 := QRat.le_of_eqv_left (QRat.eqv_symm hcongr_lhs) hp1
    let S := rSum (List.range q) (fun r => (fHat r).normSq)
    let T := QRat.ofNat q * QRat.ofNat A'.length
    change ((E : Int) * (S.num * (T.den : Int) - T.num * (S.den : Int))) * 1 ≤
      ((16 * q * q * q * q * q * 5 ^ q : Nat) : Int) * ((1 * (S.den * T.den) : Nat) : Int) at hp3
    change S.num * 1 ≤ ((2 * q * A'.length : Nat) : Int) * (S.den : Int)
    have hSd := QRat.den_int_pos S
    have hEint : (0 : Int) < (E : Int) := by omega
    have hT_num : T.num = (q : Int) * (A'.length : Int) := rfl
    have hT_den : T.den = 1 := rfl
    rw [hT_num, hT_den] at hp3
    simp only [Int.natCast_mul, Int.natCast_one] at hp3
    have h1 : ((16 * q * q * q * q * q * 5 ^ q : Nat) : Int) * (S.den : Int) ≤
        ((E * (q * A'.length) : Nat) : Int) * (S.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hE_big) (Int.le_of_lt hSd)
    simp only [Int.natCast_mul] at h1
    have h2 : (E : Int) * S.num ≤ (E : Int) * ((2 * (q : Int) * (A'.length : Int)) * (S.den : Int)) := by grind
    have h3 := Int.le_of_mul_le_mul_left h2 hEint
    simp only [Int.natCast_mul]; grind
  -- Define large spectrum `Λ := {r ∈ [1, q - 1] : |A'|³ ≤ 8 * q * |fHat r|²}`!
  let isLarge : Nat → Bool := fun r =>
    decide (r ≠ 0) && decide (QRat.ofNat (A'.length ^ 3) ≤ QRat.ofNat (8 * q) * (fHat r).normSq)
  let Λ : List Nat := (List.range q).filter isLarge
  have hΛ_len : Λ.length ≤ 16 * G * G := by
    have hlb : QRat.ofNat Λ.length * QRat.ofNat (A'.length ^ 3) ≤
        QRat.ofNat (8 * q) * rSum (List.range q) (fun r => (fHat r).normSq) := by
      have h1 : QRat.ofNat Λ.length * QRat.ofNat (A'.length ^ 3) ≈q
          rSum Λ (fun _ => QRat.ofNat (A'.length ^ 3)) :=
        QRat.eqv_symm (rSum_const Λ (QRat.ofNat (A'.length ^ 3)))
      have h2 : rSum Λ (fun _ => QRat.ofNat (A'.length ^ 3)) ≤
          rSum Λ (fun r => QRat.ofNat (8 * q) * (fHat r).normSq) := by
        apply rSum_le_rSum; intro r hr
        have hfl := (List.mem_filter.mp hr).2
        dsimp only [isLarge] at hfl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl
        exact hfl.2
      have h3 : rSum Λ (fun r => QRat.ofNat (8 * q) * (fHat r).normSq) ≤
          rSum (List.range q) (fun r => QRat.ofNat (8 * q) * (fHat r).normSq) := by
        have hsub : ∀ (l : List Nat) (p : Nat → Bool) (g : Nat → QRat),
            (∀ u ∈ l, QRat.zero ≤ g u) → rSum (l.filter p) g ≤ rSum l g := by
          intro l p g hnn; induction l with
          | nil => simp [rSum]; exact QRat.le_refl _
          | cons a as ih =>
            simp only [List.filter_cons, rSum]
            cases p a
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hrec := ih (fun u hu => hnn u (by simp [hu]))
              exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
                (QRat.add_le_add (hnn a (by simp)) hrec)
            · simp only [↓reduceIte, rSum]
              exact QRat.add_le_add (QRat.le_refl _) (ih (fun u hu => hnn u (by simp [hu])))
        exact hsub (List.range q) isLarge _ fun r _ => by
          have hnn := GaussRat.normSq_nonneg (fHat r)
          let W := (fHat r).normSq
          change (0 : Int) * (W.den : Int) ≤ W.num * 1 at hnn
          change (0 : Int) * ((1 * W.den : Nat) : Int) ≤ (((8 * q : Nat) : Int) * W.num) * 1
          have := Int.mul_nonneg (Int.natCast_nonneg (8 * q)) (by omega : 0 ≤ W.num); omega
      exact QRat.le_of_eqv_left h1 (QRat.le_trans h2 (QRat.le_of_eqv_right h3 (rSum_mul_left _ _ _)))
    have hub := QRat.le_trans hlb (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (8 * q)) hpars)
    change ((Λ.length : Int) * ((A'.length ^ 3 : Nat) : Int)) * ((1 * 1 : Nat) : Int) ≤
      (((8 * q : Nat) : Int) * ((2 * q * A'.length : Nat) : Int)) * ((1 * 1 : Nat) : Int) at hub
    have hnat : Λ.length * A'.length ^ 3 ≤ 16 * q * q * A'.length := by
      have : ((Λ.length * A'.length ^ 3 : Nat) : Int) ≤ ((16 * q * q * A'.length : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.natCast_one] at hub ⊢; grind
      exact Int.ofNat_le.mp this
    have hqq : 16 * q * q * A'.length ≤ (16 * G * G) * A'.length ^ 3 := by
      have hsq : q * q ≤ (G * A'.length) * (G * A'.length) := Nat.mul_le_mul hAdens hAdens
      have h1 := Nat.mul_le_mul_left 16 hsq
      have h2 := Nat.mul_le_mul_right A'.length h1
      have h3 : (16 * ((G * A'.length) * (G * A'.length))) * A'.length = (16 * G * G) * A'.length ^ 3 := by
        simp [Nat.pow_succ]; grind
      grind
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hnat hqq) (Nat.pow_pos hApos)
  refine ⟨Λ, hΛ_len, ?_⟩
  -- For EVERY `x < q` in `B(Λ, q / 64)`, prove `∃ a₁, a₂, a₃, a₄ ∈ A'` with `a₁ + a₂ ≡ a₃ + a₄ + x (mod q)`!
  intro x hx_lt hx_bohr
  apply Classical.byContradiction; intro hno
  -- Compute Fourier sum `FS := ∑_{r < q} |fHat r|⁴ * (χ(r * x).conj).re`:
  -- Lower bound: `FS ≥ (3/4) * |A'|⁴` (from `r = 0`, positive `r ∈ Λ`, and tail `r ∉ Λ ∪ {0}` ≤ `(1/4) |A'|⁴`)!
  let termR : Nat → QRat := fun r => (fHat r).normSq * (fHat r).normSq * (χ R.ω q (r * x)).conj.re
  have hFS_lb : QRat.ofNat (3 * A'.length ^ 4) ≤ QRat.ofNat 4 * rSum (List.range q) termR := by
    have hterm_r0 : termR 0 ≈q QRat.ofNat (A'.length ^ 4) := by
      have hf0 : fHat 0 ≈g ⟨QRat.ofNat A'.length, QRat.zero⟩ := by
        dsimp only [fHat]
        have hgen : ∀ l : List Nat, gSum l (fun a => χ R.ω q (0 * a)) ≈g ⟨QRat.ofNat l.length, QRat.zero⟩ := by
          intro l; induction l with
          | nil => simp [gSum]; exact GaussRat.eqv_refl _
          | cons a as ih =>
            simp only [gSum, List.length_cons]
            have h0 : χ R.ω q (0 * a) = GaussRat.one := by simp [χ, GaussRat.pow]
            rw [h0]
            have h1 : GaussRat.one + gSum as (fun a => χ R.ω q (0 * a)) ≈g
                GaussRat.one + ⟨QRat.ofNat as.length, QRat.zero⟩ :=
              GaussRat.eqv_add_congr (GaussRat.eqv_refl GaussRat.one) ih
            have h2 : GaussRat.one + ⟨QRat.ofNat as.length, QRat.zero⟩ ≈g ⟨QRat.ofNat (as.length + 1), QRat.zero⟩ := by
              constructor
              · unfold QRat.eqv GaussRat.one QRat.one QRat.ofNat
                change (1 * 1 + (as.length : Int) * 1) * 1 = ((as.length + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
                simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; grind
              · change QRat.zero + QRat.zero ≈q QRat.zero; decide
            exact GaussRat.eqv_trans h1 h2
        exact hgen A'
      have hns0 : (fHat 0).normSq ≈q QRat.ofNat (A'.length * A'.length) := by
        have h1 := GaussRat.normSq_eqv_congr hf0
        have h2 : (⟨QRat.ofNat A'.length, QRat.zero⟩ : GaussRat).normSq ≈q QRat.ofNat (A'.length * A'.length) := by
          unfold GaussRat.normSq QRat.eqv QRat.ofNat QRat.zero
          change (((A'.length : Int) * (A'.length : Int)) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 =
            ((A'.length * A'.length : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans h1 h2
      have hre0 : (χ R.ω q (0 * x)).conj.re = QRat.one := by simp [χ, GaussRat.pow, GaussRat.conj, GaussRat.one]
      dsimp only [termR]; rw [hre0]
      have h1 := QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_mul_congr hns0 hns0) (QRat.eqv_refl QRat.one))
        (QRat.mul_one_eqv _)
      have h2 : QRat.ofNat (A'.length * A'.length) * QRat.ofNat (A'.length * A'.length) ≈q QRat.ofNat (A'.length ^ 4) := by
        unfold QRat.eqv QRat.ofNat
        change (((A'.length * A'.length : Nat) : Int) * ((A'.length * A'.length : Nat) : Int)) * 1 =
          ((A'.length ^ 4 : Nat) : Int) * ((1 * 1 : Nat) : Int)
        have hp4 : (A'.length * A'.length) * (A'.length * A'.length) = A'.length ^ 4 := by
          simp [Nat.pow_succ, Nat.mul_assoc]
        rw [← Int.natCast_mul, hp4]; simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans h1 h2
    -- Split `List.range q = [0] ++ (List.range (q - 1)).map (· + 1)` and lower-bound every `r ≥ 1`!
    have hpos_ge : ∀ r, r ∈ List.range q → r ≠ 0 →
        (if isLarge r then QRat.zero else -(QRat.ofNat (A'.length ^ 3) * (fHat r).normSq)) ≤
        QRat.ofNat (8 * q) * termR r := by
      intro r hr hr0
      by_cases hL : isLarge r = true
      · simp only [hL, ↓reduceIte]
        have hrΛ : r ∈ Λ := List.mem_filter.mpr ⟨hr, hL⟩
        have hdist : distMod q (r * x) ≤ q / 64 := (inBohr_iff q Λ (q / 64) x).mp hx_bohr r hrΛ
        have hre_ge : QRat.mkPos 3 4 (by decide) ≤ (χ R.ω q (r * x)).re :=
          χ_re_ge_three_quarters hq hE4 R hdist
        have hre_nn : QRat.zero ≤ (χ R.ω q (r * x)).conj.re :=
          QRat.le_trans (by decide : QRat.zero ≤ QRat.mkPos 3 4 (by decide)) hre_ge
        have hns_nn := GaussRat.normSq_nonneg (fHat r)
        dsimp only [termR]
        let A := (fHat r).normSq; let B := (χ R.ω q (r * x)).conj.re
        change (0 : Int) * (A.den : Int) ≤ A.num * 1 at hns_nn
        change (0 : Int) * (B.den : Int) ≤ B.num * 1 at hre_nn
        change (0 : Int) * ((1 * ((A.den * A.den) * B.den) : Nat) : Int) ≤
          (((8 * q : Nat) : Int) * ((A.num * A.num) * B.num)) * 1
        have h1 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ A.num) (by omega : 0 ≤ A.num)) (by omega : 0 ≤ B.num)
        have h2 := Int.mul_nonneg (Int.natCast_nonneg (8 * q)) h1; omega
      · simp only [hL, Bool.false_eq_true, ↓reduceIte]
        have hlt : QRat.ofNat (8 * q) * (fHat r).normSq ≤ QRat.ofNat (A'.length ^ 3) := by
          have hnf : ¬ (QRat.ofNat (A'.length ^ 3) ≤ QRat.ofNat (8 * q) * (fHat r).normSq) := by
            intro hle; apply hL; dsimp only [isLarge]
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hr0, hle⟩
          exact QRat.le_of_lt (qrat_lt_of_not_le hnf)
        have hre_lb : -QRat.one ≤ (χ R.ω q (r * x)).conj.re := by
          have hsq : (χ R.ω q (r * x)).re * (χ R.ω q (r * x)).re ≤ QRat.one * QRat.one := by
            have h1 : (χ R.ω q (r * x)).re * (χ R.ω q (r * x)).re ≤ (χ R.ω q (r * x)).normSq := by
              unfold GaussRat.normSq
              exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
                (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
            exact QRat.le_of_eqv_right h1 (QRat.eqv_trans (χ_normSq R.unit q _) (by decide))
          exact (qrat_abs_le_of_sq_le (by decide) (QRat.le_of_eqv_right hsq (by decide))).1
        dsimp only [termR]
        let A := (fHat r).normSq; let B := (χ R.ω q (r * x)).conj.re
        have hAnn := GaussRat.normSq_nonneg (fHat r)
        change (0 : Int) * (A.den : Int) ≤ A.num * 1 at hAnn
        change (-1 : Int) * (B.den : Int) ≤ B.num * 1 at hre_lb
        change (((8 * q : Nat) : Int) * A.num) * 1 ≤ ((A'.length ^ 3 : Nat) : Int) * ((1 * A.den : Nat) : Int) at hlt
        change (-(((A'.length ^ 3 : Nat) : Int) * A.num)) * ((1 * ((A.den * A.den) * B.den) : Nat) : Int) ≤
          (((8 * q : Nat) : Int) * ((A.num * A.num) * B.num)) * ((1 * A.den : Nat) : Int)
        have hAd := QRat.den_int_pos A
        have hBd := QRat.den_int_pos B
        simp only [Int.natCast_mul, Int.natCast_one] at hlt ⊢
        have hstep1 : -(((A'.length ^ 3 : Nat) : Int) * (A.den : Int)) ≤ -(((8 * q : Nat) : Int) * A.num) := by
          simp only [Int.natCast_mul]; grind
        have hstep2 : (-((8 * q : Nat) : Int) * A.num) * (B.den : Int) ≤ (((8 * q : Nat) : Int) * A.num) * B.num := by
          have hnn8 : (0 : Int) ≤ ((8 * q : Nat) : Int) * A.num := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
          have hm := Int.mul_le_mul_of_nonneg_left hre_lb hnn8; grind
        have hstep3 : -(((A'.length ^ 3 : Nat) : Int) * (A.den : Int)) * (B.den : Int) ≤
            (((8 * q : Nat) : Int) * A.num) * B.num := by
          have hm := Int.mul_le_mul_of_nonneg_right hstep1 (Int.le_of_lt hBd); grind
        have hstep4 := Int.mul_le_mul_of_nonneg_right hstep3 (Int.mul_nonneg (by omega : 0 ≤ A.num) (Int.le_of_lt hAd))
        grind
    -- Combine `r = 0` and `r ≥ 1` across `List.range q`:
    have hall_r : ∀ r ∈ List.range q,
        (if r = 0 then QRat.ofNat (8 * q) * QRat.ofNat (A'.length ^ 4)
         else -(QRat.ofNat (A'.length ^ 3) * (fHat r).normSq)) ≤
        QRat.ofNat (8 * q) * termR r := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0; simp only [↓reduceIte]
        exact QRat.le_of_eqv_right (QRat.le_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hterm_r0))
      · simp only [hr0, ↓reduceIte]
        have h1 := hpos_ge r hr hr0
        by_cases hL : isLarge r = true
        · simp only [hL, ↓reduceIte] at h1
          have hneg_le : -(QRat.ofNat (A'.length ^ 3) * (fHat r).normSq) ≤ QRat.zero := by
            have hnn := GaussRat.normSq_nonneg (fHat r)
            let A := (fHat r).normSq
            change (0 : Int) * (A.den : Int) ≤ A.num * 1 at hnn
            change (-(((A'.length ^ 3 : Nat) : Int) * A.num)) * 1 ≤ 0 * ((1 * A.den : Nat) : Int)
            have := Int.mul_nonneg (Int.natCast_nonneg (A'.length ^ 3)) (by omega : 0 ≤ A.num); omega
          exact QRat.le_trans hneg_le h1
        · simp only [hL, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
    have hsum_all := rSum_le_rSum (List.range q) hall_r
    -- Evaluate LHS ≥ `8 * q * |A'|⁴ - |A'|³ * ∑_{r<q} |fHat r|² ≥ 6 * q * |A'|⁴`!
    have hlhs_ge : QRat.ofNat (8 * q) * QRat.ofNat (A'.length ^ 4) -
        QRat.ofNat (A'.length ^ 3) * rSum (List.range q) (fun r => (fHat r).normSq) ≤
        rSum (List.range q) (fun r => if r = 0 then QRat.ofNat (8 * q) * QRat.ofNat (A'.length ^ 4)
          else -(QRat.ofNat (A'.length ^ 3) * (fHat r).normSq)) := by
      have hsplit : List.range q = 0 :: (List.range (q - 1)).map (fun j => j + 1) := by
        have h1 : (q - 1) + 1 = q := by omega
        conv => lhs; rw [← h1, List.range_succ_eq_map]
      rw [hsplit]
      simp only [rSum, ↓reduceIte]
      have htail_eq : rSum ((List.range (q - 1)).map (fun j => j + 1))
          (fun r => if r = 0 then QRat.ofNat (8 * q) * QRat.ofNat (A'.length ^ 4)
            else -(QRat.ofNat (A'.length ^ 3) * (fHat r).normSq)) ≈q
          -(QRat.ofNat (A'.length ^ 3) * rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => (fHat r).normSq)) := by
        have h1 : rSum ((List.range (q - 1)).map (fun j => j + 1))
            (fun r => if r = 0 then QRat.ofNat (8 * q) * QRat.ofNat (A'.length ^ 4)
              else -(QRat.ofNat (A'.length ^ 3) * (fHat r).normSq)) ≈q
            rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => -(QRat.ofNat (A'.length ^ 3) * (fHat r).normSq)) := by
          apply rSum_eqv_congr; intro r hr
          rw [List.mem_map] at hr; obtain ⟨j, _, rfl⟩ := hr
          have hnz : j + 1 ≠ 0 := by omega
          simp only [hnz, ↓reduceIte]; exact QRat.eqv_refl _
        have hneg : ∀ (l : List Nat) (g : Nat → QRat), rSum l (fun u => -g u) ≈q -(rSum l g) := by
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
        have h2 := hneg ((List.range (q - 1)).map (fun j => j + 1)) (fun r => QRat.ofNat (A'.length ^ 3) * (fHat r).normSq)
        have h3 := rSum_mul_left ((List.range (q - 1)).map (fun j => j + 1)) (QRat.ofNat (A'.length ^ 3)) (fun r => (fHat r).normSq)
        have h4 : -(rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => QRat.ofNat (A'.length ^ 3) * (fHat r).normSq)) ≈q
            -(QRat.ofNat (A'.length ^ 3) * rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => (fHat r).normSq)) := by
          unfold QRat.eqv at h3 ⊢
          let a := rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => QRat.ofNat (A'.length ^ 3) * (fHat r).normSq)
          let b := QRat.ofNat (A'.length ^ 3) * rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => (fHat r).normSq)
          change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int); grind
        exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h4)
      have h0nn : QRat.zero ≤ (fHat 0).normSq := GaussRat.normSq_nonneg _
      have htail_le : rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => (fHat r).normSq) ≤
          (fHat 0).normSq + rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => (fHat r).normSq) :=
        QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _)) (QRat.add_le_add h0nn (QRat.le_refl _))
      have hmul_le := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (A'.length ^ 3)) htail_le
      have hfin : QRat.ofNat (8 * q) * QRat.ofNat (A'.length ^ 4) -
          QRat.ofNat (A'.length ^ 3) * ((fHat 0).normSq + rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => (fHat r).normSq)) ≤
          QRat.ofNat (8 * q) * QRat.ofNat (A'.length ^ 4) +
          -(QRat.ofNat (A'.length ^ 3) * rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => (fHat r).normSq)) := by
        let X := QRat.ofNat (8 * q) * QRat.ofNat (A'.length ^ 4)
        let U := QRat.ofNat (A'.length ^ 3) * rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => (fHat r).normSq)
        let V := QRat.ofNat (A'.length ^ 3) * ((fHat 0).normSq + rSum ((List.range (q - 1)).map (fun j => j + 1)) (fun r => (fHat r).normSq))
        change U.num * (V.den : Int) ≤ V.num * (U.den : Int) at hmul_le
        change (X.num * (V.den : Int) - V.num * (X.den : Int)) * ((X.den * U.den : Nat) : Int) ≤
          (X.num * (U.den : Int) + (-U.num) * (X.den : Int)) * ((X.den * V.den : Nat) : Int)
        have hXd := QRat.den_int_pos X
        simp only [Int.natCast_mul]
        have := Int.mul_le_mul_of_nonneg_right hmul_le (Int.mul_nonneg (Int.le_of_lt hXd) (Int.le_of_lt hXd)); grind
      exact QRat.le_of_eqv_right hfin (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_symm htail_eq))
    have h6q : QRat.ofNat (6 * q * A'.length ^ 4) ≤
        QRat.ofNat (8 * q) * QRat.ofNat (A'.length ^ 4) -
        QRat.ofNat (A'.length ^ 3) * rSum (List.range q) (fun r => (fHat r).normSq) := by
      have hp_mul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (A'.length ^ 3)) hpars
      let S := QRat.ofNat (A'.length ^ 3) * rSum (List.range q) (fun r => (fHat r).normSq)
      change S.num * ((1 * 1 : Nat) : Int) ≤ (((A'.length ^ 3 : Nat) : Int) * ((2 * q * A'.length : Nat) : Int)) * (S.den : Int) at hp_mul
      change ((6 * q * A'.length ^ 4 : Nat) : Int) * (((1 * 1) * S.den : Nat) : Int) ≤
        ((((8 * q : Nat) : Int) * ((A'.length ^ 4 : Nat) : Int)) * (S.den : Int) - S.num * ((1 * 1 : Nat) : Int)) * 1
      have hpow : A'.length ^ 3 * A'.length = A'.length ^ 4 := (Nat.pow_succ _ 3).symm
      have hcast : ((A'.length ^ 3 : Nat) : Int) * (A'.length : Int) = ((A'.length ^ 4 : Nat) : Int) := by
        rw [← Int.natCast_mul, hpow]
      simp only [Int.natCast_mul, Int.natCast_one] at hp_mul ⊢; grind
    have hchain := QRat.le_trans h6q (QRat.le_trans hlhs_ge (QRat.le_of_eqv_right hsum_all (rSum_mul_left _ _ _)))
    let FS := rSum (List.range q) termR
    change ((6 * q * A'.length ^ 4 : Nat) : Int) * ((1 * FS.den : Nat) : Int) ≤
      (((8 * q : Nat) : Int) * FS.num) * 1 at hchain
    change ((3 * A'.length ^ 4 : Nat) : Int) * ((1 * FS.den : Nat) : Int) ≤ (4 * FS.num) * 1
    simp only [Int.natCast_mul, Int.natCast_one] at hchain ⊢
    have h2q_pos : (0 : Int) < 2 * (q : Int) := by omega
    have h2 : (2 * (q : Int)) * ((3 * ((A'.length ^ 4 : Nat) : Int)) * (FS.den : Int)) ≤
        (2 * (q : Int)) * (4 * FS.num) := by grind
    have h3 := Int.le_of_mul_le_mul_left h2 h2q_pos
    grind
  -- Upper bound: since NO `(a₁, a₂, a₃, a₄) ∈ A'⁴` satisfies `a₁ + a₂ ≡ a₃ + a₄ + x (mod q)`,
  -- EVERY `4`-tuple has `s = subMod q (a₁ + a₂) (a₃ + a₄ + x) ≠ 0`, so `FS ≤ 1/4 < 3/4 * |A'|⁴`!
  have hFS_ub : QRat.ofNat 4 * rSum (List.range q) termR ≤ QRat.ofNat 1 := by
    -- Expand `termR r = (fHat r * fHat r * (fHat r).conj * (fHat r).conj * (χ(r*x)).conj).re`
    -- into a 4-fold sum over `a₁, a₂, a₃, a₄ ∈ A'`, then swap `r` inside!
    let prod5 : Nat → Nat → Nat → Nat → Nat → GaussRat := fun r a₁ a₂ a₃ a₄ =>
      χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * (χ R.ω q (r * a₃)).conj *
      (χ R.ω q (r * a₄)).conj * (χ R.ω q (r * x)).conj
    have hexp_r : ∀ r : Nat, termR r ≈q
        rSum A' (fun a₁ => rSum A' (fun a₂ => rSum A' (fun a₃ => rSum A' (fun a₄ => (prod5 r a₁ a₂ a₃ a₄).re)))) := by
      intro r
      -- Note `⟨z.normSq, 0⟩ ≈g z * z.conj` and `⟨z.normSq * z.normSq, 0⟩ * u ≈g z * z * z.conj * z.conj * u`!
      have hzz : ∀ z : GaussRat, z * z.conj ≈g ⟨z.normSq, QRat.zero⟩ := by
        intro z; unfold GaussRat.conj GaussRat.normSq QRat.zero
        constructor
        · unfold QRat.eqv; let a := z.re; let b := z.im
          change ((a.num * a.num) * ((b.den * b.den : Nat) : Int) - (b.num * (-b.num)) * ((a.den * a.den : Nat) : Int)) *
              (((a.den * a.den) * (b.den * b.den) : Nat) : Int) =
            ((a.num * a.num) * ((b.den * b.den : Nat) : Int) + (b.num * b.num) * ((a.den * a.den : Nat) : Int)) *
              (((a.den * a.den) * (b.den * b.den) : Nat) : Int)
          grind
        · unfold QRat.eqv; let a := z.re; let b := z.im
          change ((a.num * (-b.num)) * ((b.den * a.den : Nat) : Int) + (b.num * a.num) * ((a.den * b.den : Nat) : Int)) * 1 =
            0 * (((a.den * b.den) * (b.den * a.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
      have hconj_gSum : ∀ (l : List Nat) (g : Nat → GaussRat), (gSum l g).conj ≈g gSum l (fun a => (g a).conj) := by
        intro l g; induction l with
        | nil => simp [gSum]; exact ⟨QRat.eqv_refl _, by decide⟩
        | cons a as ih =>
          simp only [gSum]
          have h1 : (g a + gSum as g).conj ≈g (g a).conj + (gSum as g).conj := by
            unfold GaussRat.conj; constructor
            · exact QRat.eqv_refl _
            · unfold QRat.eqv; let u := (g a).im; let v := (gSum as g).im
              change (-(u.num * (v.den : Int) + v.num * (u.den : Int))) * ((u.den * v.den : Nat) : Int) =
                ((-u.num) * (v.den : Int) + (-v.num) * (u.den : Int)) * ((u.den * v.den : Nat) : Int); grind
          exact GaussRat.eqv_trans h1 (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih)
      have hterm_g : termR r ≈q (fHat r * fHat r * (fHat r).conj * (fHat r).conj * (χ R.ω q (r * x)).conj).re := by
        let z := fHat r; let u := (χ R.ω q (r * x)).conj
        have h1 : z * z * z.conj * z.conj ≈g (z * z.conj) * (z * z.conj) := by
          have s1 := GaussRat.mul_assoc_eqv z z z.conj
          have s2 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl z) (GaussRat.mul_comm_eqv z z.conj)
          have s3 := GaussRat.eqv_symm (GaussRat.mul_assoc_eqv z z.conj z)
          have s4 := GaussRat.eqv_mul_congr (GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)) (GaussRat.eqv_refl z.conj)
          exact GaussRat.eqv_trans s4 (GaussRat.mul_assoc_eqv (z * z.conj) z z.conj)
        have h2 : (z * z.conj) * (z * z.conj) ≈g ⟨z.normSq * z.normSq, QRat.zero⟩ := by
          have m1 := GaussRat.eqv_mul_congr (hzz z) (hzz z)
          have m2 : (⟨z.normSq, QRat.zero⟩ : GaussRat) * ⟨z.normSq, QRat.zero⟩ ≈g ⟨z.normSq * z.normSq, QRat.zero⟩ := by
            constructor
            · unfold QRat.eqv QRat.zero; let w := z.normSq
              change ((w.num * w.num) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((w.den * w.den : Nat) : Int)) * ((w.den * w.den : Nat) : Int) =
                (w.num * w.num) * (((w.den * w.den) * (1 * 1) : Nat) : Int)
              simp only [Int.natCast_mul, Int.natCast_one]; grind
            · unfold QRat.eqv QRat.zero; let w := z.normSq
              change ((w.num * 0) * ((1 * w.den : Nat) : Int) + (0 * w.num) * ((w.den * 1 : Nat) : Int)) * 1 = 0 * _; grind
          exact GaussRat.eqv_trans m1 m2
        have h3 := GaussRat.eqv_mul_congr (GaussRat.eqv_trans h1 h2) (GaussRat.eqv_refl u)
        have hre : (⟨z.normSq * z.normSq, QRat.zero⟩ * u).re ≈q z.normSq * z.normSq * u.re := by
          unfold QRat.eqv QRat.zero; let w := z.normSq * z.normSq; let a := u.re; let b := u.im
          change ((w.num * a.num) * ((1 * b.den : Nat) : Int) - (0 * b.num) * ((w.den * a.den : Nat) : Int)) * ((w.den * a.den : Nat) : Int) =
            (w.num * a.num) * (((w.den * a.den) * (1 * b.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_symm (QRat.eqv_trans h3.1 hre)
      -- Expand 4-fold `gSum` product via `gSum_mul_right` & `gSum_mul_left`:
      have hg_mul_r : ∀ (l : List Nat) (g : Nat → GaussRat) (c : GaussRat),
          gSum l g * c ≈g gSum l (fun a => g a * c) := fun l g c =>
        GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ c)
          (GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_mul_left l c g))
            (gSum_eqv_congr l fun a _ => GaussRat.mul_comm_eqv c (g a)))
      have hg4 : fHat r * fHat r * (fHat r).conj * (fHat r).conj * (χ R.ω q (r * x)).conj ≈g
          gSum A' (fun a₁ => gSum A' (fun a₂ => gSum A' (fun a₃ => gSum A' (fun a₄ => prod5 r a₁ a₂ a₃ a₄)))) := by
        let G1 := gSum A' (fun a => χ R.ω q (r * a))
        let Gc := gSum A' (fun a => (χ R.ω q (r * a)).conj)
        have hfc := hconj_gSum A' (fun a => χ R.ω q (r * a))
        have hsub : G1 * G1 * (fHat r).conj * (fHat r).conj * (χ R.ω q (r * x)).conj ≈g
            G1 * G1 * Gc * Gc * (χ R.ω q (r * x)).conj :=
          GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) hfc) hfc) (GaussRat.eqv_refl _)
        have e1 : G1 * G1 * Gc * Gc * (χ R.ω q (r * x)).conj ≈g
            gSum A' (fun a₁ => χ R.ω q (r * a₁) * G1 * Gc * Gc * (χ R.ω q (r * x)).conj) := by
          have s1 := GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr (hg_mul_r A' (fun a₁ => χ R.ω q (r * a₁)) G1) (GaussRat.eqv_refl Gc)) (GaussRat.eqv_refl Gc)) (GaussRat.eqv_refl (χ R.ω q (r * x)).conj)
          have s2 := GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr (hg_mul_r A' (fun a₁ => χ R.ω q (r * a₁) * G1) Gc) (GaussRat.eqv_refl Gc)) (GaussRat.eqv_refl (χ R.ω q (r * x)).conj)
          have s3 := GaussRat.eqv_mul_congr (hg_mul_r A' (fun a₁ => χ R.ω q (r * a₁) * G1 * Gc) Gc) (GaussRat.eqv_refl (χ R.ω q (r * x)).conj)
          have s4 := hg_mul_r A' (fun a₁ => χ R.ω q (r * a₁) * G1 * Gc * Gc) (χ R.ω q (r * x)).conj
          exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 (GaussRat.eqv_trans s3 s4))
        have e2 : ∀ a₁, χ R.ω q (r * a₁) * G1 * Gc * Gc * (χ R.ω q (r * x)).conj ≈g
            gSum A' (fun a₂ => χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * Gc * Gc * (χ R.ω q (r * x)).conj) := by
          intro a₁
          have s1 := GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr (GaussRat.eqv_symm (gSum_mul_left A' (χ R.ω q (r * a₁)) (fun a₂ => χ R.ω q (r * a₂)))) (GaussRat.eqv_refl Gc)) (GaussRat.eqv_refl Gc)) (GaussRat.eqv_refl (χ R.ω q (r * x)).conj)
          have s2 := GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr (hg_mul_r A' (fun a₂ => χ R.ω q (r * a₁) * χ R.ω q (r * a₂)) Gc) (GaussRat.eqv_refl Gc)) (GaussRat.eqv_refl (χ R.ω q (r * x)).conj)
          have s3 := GaussRat.eqv_mul_congr (hg_mul_r A' (fun a₂ => χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * Gc) Gc) (GaussRat.eqv_refl (χ R.ω q (r * x)).conj)
          have s4 := hg_mul_r A' (fun a₂ => χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * Gc * Gc) (χ R.ω q (r * x)).conj
          exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 (GaussRat.eqv_trans s3 s4))
        have e3 : ∀ a₁ a₂, χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * Gc * Gc * (χ R.ω q (r * x)).conj ≈g
            gSum A' (fun a₃ => χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * (χ R.ω q (r * a₃)).conj * Gc * (χ R.ω q (r * x)).conj) := by
          intro a₁ a₂
          have s1 := GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr (GaussRat.eqv_symm (gSum_mul_left A' (χ R.ω q (r * a₁) * χ R.ω q (r * a₂)) (fun a₃ => (χ R.ω q (r * a₃)).conj))) (GaussRat.eqv_refl Gc)) (GaussRat.eqv_refl (χ R.ω q (r * x)).conj)
          have s2 := GaussRat.eqv_mul_congr (hg_mul_r A' (fun a₃ => χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * (χ R.ω q (r * a₃)).conj) Gc) (GaussRat.eqv_refl (χ R.ω q (r * x)).conj)
          have s3 := hg_mul_r A' (fun a₃ => χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * (χ R.ω q (r * a₃)).conj * Gc) (χ R.ω q (r * x)).conj
          exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
        have e4 : ∀ a₁ a₂ a₃, χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * (χ R.ω q (r * a₃)).conj * Gc * (χ R.ω q (r * x)).conj ≈g
            gSum A' (fun a₄ => prod5 r a₁ a₂ a₃ a₄) := by
          intro a₁ a₂ a₃
          have s1 := GaussRat.eqv_mul_congr (GaussRat.eqv_symm (gSum_mul_left A' (χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * (χ R.ω q (r * a₃)).conj) (fun a₄ => (χ R.ω q (r * a₄)).conj))) (GaussRat.eqv_refl (χ R.ω q (r * x)).conj)
          have s2 := hg_mul_r A' (fun a₄ => χ R.ω q (r * a₁) * χ R.ω q (r * a₂) * (χ R.ω q (r * a₃)).conj * (χ R.ω q (r * a₄)).conj) (χ R.ω q (r * x)).conj
          exact GaussRat.eqv_trans s1 s2
        exact GaussRat.eqv_trans hsub (GaussRat.eqv_trans e1 (gSum_eqv_congr A' fun a₁ _ =>
          GaussRat.eqv_trans (e2 a₁) (gSum_eqv_congr A' fun a₂ _ =>
            GaussRat.eqv_trans (e3 a₁ a₂) (gSum_eqv_congr A' fun a₃ _ => e4 a₁ a₂ a₃))))
      have hre4 : (gSum A' (fun a₁ => gSum A' (fun a₂ => gSum A' (fun a₃ => gSum A' (fun a₄ => prod5 r a₁ a₂ a₃ a₄))))).re ≈q
          rSum A' (fun a₁ => rSum A' (fun a₂ => rSum A' (fun a₃ => rSum A' (fun a₄ => (prod5 r a₁ a₂ a₃ a₄).re)))) := by
        have r1 := gSum_re_eqv A' (fun a₁ => gSum A' (fun a₂ => gSum A' (fun a₃ => gSum A' (fun a₄ => prod5 r a₁ a₂ a₃ a₄))))
        have r2 := rSum_eqv_congr A' fun a₁ _ => gSum_re_eqv A' (fun a₂ => gSum A' (fun a₃ => gSum A' (fun a₄ => prod5 r a₁ a₂ a₃ a₄)))
        have r3 := rSum_eqv_congr A' fun a₁ _ => rSum_eqv_congr A' fun a₂ _ => gSum_re_eqv A' (fun a₃ => gSum A' (fun a₄ => prod5 r a₁ a₂ a₃ a₄))
        have r4 := rSum_eqv_congr A' fun a₁ _ => rSum_eqv_congr A' fun a₂ _ => rSum_eqv_congr A' fun a₃ _ => gSum_re_eqv A' (fun a₄ => prod5 r a₁ a₂ a₃ a₄)
        exact QRat.eqv_trans r1 (QRat.eqv_trans r2 (QRat.eqv_trans r3 r4))
      exact QRat.eqv_trans hterm_g (QRat.eqv_trans hg4.1 hre4)
    -- Swap `r` inside all 4 sums over `A'`:
    have hswap : rSum (List.range q) termR ≈q
        rSum A' (fun a₁ => rSum A' (fun a₂ => rSum A' (fun a₃ => rSum A' (fun a₄ =>
          rSum (List.range q) (fun r => (prod5 r a₁ a₂ a₃ a₄).re))))) := by
      have s0 := rSum_eqv_congr (List.range q) fun r _ => hexp_r r
      have s1 := rSum_swap (List.range q) A' (fun r a₁ => rSum A' (fun a₂ => rSum A' (fun a₃ => rSum A' (fun a₄ => (prod5 r a₁ a₂ a₃ a₄).re))))
      have s2 := rSum_eqv_congr A' fun a₁ _ => rSum_swap (List.range q) A' (fun r a₂ => rSum A' (fun a₃ => rSum A' (fun a₄ => (prod5 r a₁ a₂ a₃ a₄).re)))
      have s3 := rSum_eqv_congr A' fun a₁ _ => rSum_eqv_congr A' fun a₂ _ => rSum_swap (List.range q) A' (fun r a₃ => rSum A' (fun a₄ => (prod5 r a₁ a₂ a₃ a₄).re))
      have s4 := rSum_eqv_congr A' fun a₁ _ => rSum_eqv_congr A' fun a₂ _ => rSum_eqv_congr A' fun a₃ _ => rSum_swap (List.range q) A' (fun r a₄ => (prod5 r a₁ a₂ a₃ a₄).re)
      exact QRat.eqv_trans s0 (QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans s3 s4)))
    -- Bound EACH inner `r`-sum by `QRat.mkPos (64 * q^3 * 5^q) E` (since `s = subMod q (a₁+a₂) (a₃+a₄+x) ≠ 0`)!
    let U_tup := QRat.mkPos (64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int)) E (by omega)
    have htup_le : ∀ a₁ ∈ A', ∀ a₂ ∈ A', ∀ a₃ ∈ A', ∀ a₄ ∈ A',
        rSum (List.range q) (fun r => (prod5 r a₁ a₂ a₃ a₄).re) ≤ U_tup := by
      intro a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄
      let s := subMod q (a₁ + a₂) (a₃ + a₄ + x)
      have hs_nz : s ≠ 0 := by
        intro hs0; apply hno
        refine ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, ?_⟩
        have h1 := addMod_subMod_cancel (by omega : 0 < q) (Nat.mod_lt (a₁ + a₂) (by omega)) (a₃ + a₄ + x)
        have h2 : subMod q ((a₁ + a₂) % q) (a₃ + a₄ + x) = s := by unfold s subMod; simp only [Nat.mod_mod]
        rw [h2, hs0] at h1
        have h3 : addMod q 0 (a₃ + a₄ + x) = (a₃ + a₄ + x) % q := by unfold addMod; rw [Nat.zero_add]
        rw [h3] at h1
        exact h1.symm
      have hs_lt : s < q := subMod_lt (by omega) _ _
      -- Split `gSum (List.range q) (prod5 · a₁ a₂ a₃ a₄) = gSum (List.range q) (χ(r*s)) + errSum`!
      let S_all := gSum (List.range q) (fun r => prod5 r a₁ a₂ a₃ a₄)
      let S_χ := gSum (List.range q) (fun r => χ R.ω q (r * s))
      let S_err := gSum (List.range q) (fun r => prod5 r a₁ a₂ a₃ a₄ - χ R.ω q (r * s))
      have hre_all : rSum (List.range q) (fun r => (prod5 r a₁ a₂ a₃ a₄).re) ≈q S_all.re :=
        QRat.eqv_symm (gSum_re_eqv (List.range q) _)
      have hS_dec : S_all ≈g S_χ + S_err := by
        have hgen : ∀ l : List Nat, gSum l (fun r => prod5 r a₁ a₂ a₃ a₄) ≈g
            gSum l (fun r => χ R.ω q (r * s)) + gSum l (fun r => prod5 r a₁ a₂ a₃ a₄ - χ R.ω q (r * s)) := by
          intro l; induction l with
          | nil => simp [gSum]; exact GaussRat.eqv_symm (GaussRat.add_zero_eqv _)
          | cons r rs ih =>
            simp only [gSum]
            have h1 : prod5 r a₁ a₂ a₃ a₄ ≈g χ R.ω q (r * s) + (prod5 r a₁ a₂ a₃ a₄ - χ R.ω q (r * s)) := by
              have hq : ∀ u v : QRat, u ≈q v + (u - v) := by
                intro u v; unfold QRat.eqv
                change u.num * ((v.den * (u.den * v.den) : Nat) : Int) =
                  (v.num * ((u.den * v.den : Nat) : Int) + (u.num * (v.den : Int) - v.num * (u.den : Int)) * (v.den : Int)) * (u.den : Int)
                simp only [Int.natCast_mul]; grind
              exact ⟨hq _ _, hq _ _⟩
            have h2 := GaussRat.eqv_add_congr h1 ih
            have h3 : (χ R.ω q (r * s) + (prod5 r a₁ a₂ a₃ a₄ - χ R.ω q (r * s))) +
                (gSum rs (fun r => χ R.ω q (r * s)) + gSum rs (fun r => prod5 r a₁ a₂ a₃ a₄ - χ R.ω q (r * s))) ≈g
                (χ R.ω q (r * s) + gSum rs (fun r => χ R.ω q (r * s))) +
                ((prod5 r a₁ a₂ a₃ a₄ - χ R.ω q (r * s)) + gSum rs (fun r => prod5 r a₁ a₂ a₃ a₄ - χ R.ω q (r * s))) := by
              have hq : ∀ a b c d : QRat, (a + b) + (c + d) ≈q (a + c) + (b + d) := by
                intro a b c d; unfold QRat.eqv
                change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((c.den * d.den : Nat) : Int) +
                        (c.num * (d.den : Int) + d.num * (c.den : Int)) * ((a.den * b.den : Nat) : Int)) *
                        (((a.den * c.den) * (b.den * d.den) : Nat) : Int) =
                  ((a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) +
                   (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)) *
                  (((a.den * b.den) * (c.den * d.den) : Nat) : Int)
                simp only [Int.natCast_mul]; grind
              exact ⟨hq _ _ _ _, hq _ _ _ _⟩
            exact GaussRat.eqv_trans h2 h3
        exact hgen (List.range q)
      have hSχ_bd : S_χ.normSq ≤ QRat.mkPos (64 * ((q ^ 6 : Nat) : Int) * ((5 ^ q : Nat) : Int)) (E * E) (by have := Nat.mul_pos hE_pos hE_pos; omega) := by
        have hgb := geom_sum_χ_full_bound (by omega : 3 ≤ q) hE_pos R (by omega : 1 ≤ s) hs_lt
        have hcomm : S_χ ≈g gSum (List.range q) (fun r => χ R.ω q (s * r)) :=
          gSum_eqv_congr (List.range q) fun r _ => by rw [Nat.mul_comm r s]; exact GaussRat.eqv_refl _
        have hgb' := QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) (GaussRat.normSq_eqv_congr hcomm)) hgb
        let V := S_χ.normSq
        change (((E * E : Nat) : Int) * V.num) * 1 ≤ ((64 * q * q * q * q * q * q * 5 ^ q : Nat) : Int) * ((1 * V.den : Nat) : Int) at hgb'
        change V.num * ((E * E : Nat) : Int) ≤ (64 * ((q ^ 6 : Nat) : Int) * ((5 ^ q : Nat) : Int)) * (V.den : Int)
        have hq6 : q * q * q * q * q * q = q ^ 6 := by simp [Nat.pow_succ, Nat.mul_assoc]
        have h64 : 64 * q * q * q * q * q * q = 64 * q ^ 6 := by rw [← hq6]; grind
        rw [h64] at hgb'
        simp only [Int.natCast_mul, Int.natCast_one] at hgb' ⊢; grind
      have hSerr_bd : S_err.normSq ≤ QRat.mkPos (128 * (q : Int) * (q : Int)) (E * E) (by have := Nat.mul_pos hE_pos hE_pos; omega) := by
        have hcs := normSq_gSum_le_rSum (List.range q) (fun r => prod5 r a₁ a₂ a₃ a₄ - χ R.ω q (r * s))
        rw [List.length_range] at hcs
        have hsum := rSum_le_of_le_const (List.range q) (f := fun r => (prod5 r a₁ a₂ a₃ a₄ - χ R.ω q (r * s)).normSq)
          (M := QRat.ofNat 128 * (R.ω.pow q - GaussRat.one).normSq)
          fun r _ => χ_five_bogolyubov_approx (by omega) R r a₁ a₂ a₃ a₄ x
        rw [List.length_range] at hsum
        have hcomb := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg q) hsum)
        have hcl := R.pow_P_close
        let V := S_err.normSq; let W := (R.ω.pow q - GaussRat.one).normSq
        change (((E * E : Nat) : Int) * W.num) * 1 ≤ 1 * ((1 * W.den : Nat) : Int) at hcl
        change V.num * ((1 * (1 * (1 * W.den)) : Nat) : Int) ≤
          ((q : Int) * ((q : Int) * (128 * W.num))) * (V.den : Int) at hcomb
        change V.num * ((E * E : Nat) : Int) ≤ (128 * (q : Int) * (q : Int)) * (V.den : Int)
        have hVd := QRat.den_int_pos V; have hWd := QRat.den_int_pos W
        simp only [Int.natCast_mul, Int.natCast_one] at hcl hcomb ⊢
        have h1 := Int.mul_le_mul_of_nonneg_right hcomb (Int.mul_nonneg (by omega : (0 : Int) ≤ (E : Int)) (by omega : (0 : Int) ≤ (E : Int)))
        have h2 := Int.mul_le_mul_of_nonneg_right hcl (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 128) (by omega : (0 : Int) ≤ (q : Int))) (by omega : (0 : Int) ≤ (q : Int))) (Int.le_of_lt hVd))
        have h3 : (W.den : Int) * (V.num * ((E : Int) * (E : Int))) ≤ (W.den : Int) * ((128 * (q : Int) * (q : Int)) * (V.den : Int)) := by grind
        exact Int.le_of_mul_le_mul_left h3 hWd
      have hSall_ns : S_all.normSq ≤ U_tup * U_tup := by
        have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hS_dec) (normSq_add_le_two S_χ S_err)
        have hsum2 := QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hSχ_bd)
                                      (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hSerr_bd)
        have hle_U2 : QRat.ofInt 2 * QRat.mkPos (64 * ((q ^ 6 : Nat) : Int) * ((5 ^ q : Nat) : Int)) (E * E) (by have := Nat.mul_pos hE_pos hE_pos; omega) +
            QRat.ofInt 2 * QRat.mkPos (128 * (q : Int) * (q : Int)) (E * E) (by have := Nat.mul_pos hE_pos hE_pos; omega) ≤ U_tup * U_tup := by
          dsimp only [U_tup]
          change ((2 * (64 * ((q ^ 6 : Nat) : Int) * ((5 ^ q : Nat) : Int))) * ((1 * (E * E) : Nat) : Int) +
                  (2 * (128 * (q : Int) * (q : Int))) * ((1 * (E * E) : Nat) : Int)) * ((E * E : Nat) : Int) ≤
            ((64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int)) * (64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int))) *
            (((1 * (E * E)) * (1 * (E * E)) : Nat) : Int)
          have h5q : (1 : Int) ≤ ((5 ^ q : Nat) : Int) := Int.ofNat_le.mpr (Nat.pow_pos (by omega))
          have h5q2 : ((5 ^ q : Nat) : Int) ≤ ((5 ^ q : Nat) : Int) * ((5 ^ q : Nat) : Int) := by
            have := Int.mul_le_mul_of_nonneg_left h5q (by omega : (0 : Int) ≤ ((5 ^ q : Nat) : Int)); grind
          have hq6_eq : ((q ^ 3 : Nat) : Int) * ((q ^ 3 : Nat) : Int) = ((q ^ 6 : Nat) : Int) := by
            rw [← Int.natCast_mul, ← Nat.pow_add]
          have hq26 : (q : Int) * (q : Int) ≤ ((q ^ 6 : Nat) : Int) := by
            have h1 : q * q = q ^ 2 := by simp [Nat.pow_succ]
            have h2 : q ^ 2 ≤ q ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
            rw [← Int.natCast_mul, h1]; exact Int.ofNat_le.mpr h2
          have hnum : 2 * (64 * ((q ^ 6 : Nat) : Int) * ((5 ^ q : Nat) : Int)) + 2 * (128 * (q : Int) * (q : Int)) ≤
              (64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int)) * (64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int)) := by
            have h256 : 256 * ((q : Int) * (q : Int)) ≤ 256 * ((q ^ 6 : Nat) : Int) * ((5 ^ q : Nat) : Int) := by
              have ha := Int.mul_le_mul_of_nonneg_left hq26 (by omega : (0 : Int) ≤ 256)
              have hb := Int.mul_le_mul_of_nonneg_left h5q (by omega : (0 : Int) ≤ 256 * ((q ^ 6 : Nat) : Int))
              grind
            have h4096 : 4096 * ((q ^ 6 : Nat) : Int) * ((5 ^ q : Nat) : Int) ≤
                (64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int)) * (64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int)) := by
              have ha := Int.mul_le_mul_of_nonneg_left h5q2 (by omega : (0 : Int) ≤ 4096 * ((q ^ 6 : Nat) : Int))
              have hb : (64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int)) * (64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int)) =
                  (4096 * ((q ^ 6 : Nat) : Int)) * (((5 ^ q : Nat) : Int) * ((5 ^ q : Nat) : Int)) := by
                rw [← hq6_eq]; grind
              grind
            have hnn6 : (0 : Int) ≤ ((q ^ 6 : Nat) : Int) * ((5 ^ q : Nat) : Int) :=
              Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
            grind
          have hE2_nn : (0 : Int) ≤ ((E * E : Nat) : Int) * ((E * E : Nat) : Int) :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          simp only [Int.natCast_mul, Int.natCast_one]
          have hm := Int.mul_le_mul_of_nonneg_right hnum hE2_nn; simp only [Int.natCast_mul] at hm; grind
        exact QRat.le_trans htri (QRat.le_trans hsum2 hle_U2)
      have hre_sq : S_all.re * S_all.re ≤ U_tup * U_tup := by
        have h1 : S_all.re * S_all.re ≤ S_all.normSq := by
          unfold GaussRat.normSq
          exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
            (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
        exact QRat.le_trans h1 hSall_ns
      have hU_nn : QRat.zero ≤ U_tup := by
        dsimp only [U_tup]; change (0 : Int) * (E : Int) ≤ (64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int)) * 1
        have := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 64) (Int.natCast_nonneg (q ^ 3))) (Int.natCast_nonneg (5 ^ q)); omega
      exact QRat.le_of_eqv_left hre_all (qrat_abs_le_of_sq_le hU_nn hre_sq).2
    -- Sum `U_tup` over `A'⁴` (`|A'|⁴ ≤ q⁴`): `4 * |A'|⁴ * U_tup ≤ 1`!
    have h4fold : rSum A' (fun a₁ => rSum A' (fun a₂ => rSum A' (fun a₃ => rSum A' (fun a₄ =>
        rSum (List.range q) (fun r => (prod5 r a₁ a₂ a₃ a₄).re))))) ≤
        QRat.ofNat A'.length * (QRat.ofNat A'.length * (QRat.ofNat A'.length * (QRat.ofNat A'.length * U_tup))) := by
      apply rSum_le_of_le_const A' (f := fun a₁ => rSum A' (fun a₂ => rSum A' (fun a₃ => rSum A' (fun a₄ =>
        rSum (List.range q) (fun r => (prod5 r a₁ a₂ a₃ a₄).re)))))
      intro a₁ ha₁
      apply rSum_le_of_le_const A' (f := fun a₂ => rSum A' (fun a₃ => rSum A' (fun a₄ =>
        rSum (List.range q) (fun r => (prod5 r a₁ a₂ a₃ a₄).re))))
      intro a₂ ha₂
      apply rSum_le_of_le_const A' (f := fun a₃ => rSum A' (fun a₄ =>
        rSum (List.range q) (fun r => (prod5 r a₁ a₂ a₃ a₄).re)))
      intro a₃ ha₃
      apply rSum_le_of_le_const A' (f := fun a₄ =>
        rSum (List.range q) (fun r => (prod5 r a₁ a₂ a₃ a₄).re))
      intro a₄ ha₄
      exact htup_le a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄
    have hcomb := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 4)
      (QRat.le_of_eqv_left hswap h4fold)
    have hfin_ub : QRat.ofNat 4 * (QRat.ofNat A'.length * (QRat.ofNat A'.length * (QRat.ofNat A'.length * (QRat.ofNat A'.length * U_tup)))) ≤ QRat.ofNat 1 := by
      have hA_le_q : A'.length ≤ q := by
        have := length_le_of_inj_into id hAnd (fun a ha => List.mem_range.mpr (hAlt a ha)) (fun _ _ _ _ h => h)
        rwa [List.length_range] at this
      have hA4_le : A'.length * A'.length * A'.length * A'.length ≤ q ^ 4 := by
        have h2 := Nat.mul_le_mul hA_le_q hA_le_q
        have h4 := Nat.mul_le_mul h2 h2
        simpa [Nat.pow_succ, Nat.mul_assoc] using h4
      have hnum_le : 4 * (A'.length * A'.length * A'.length * A'.length) * (64 * q ^ 3 * 5 ^ q) ≤ E := by
        dsimp only [E]
        have h1 := Nat.mul_le_mul_right (64 * q ^ 3 * 5 ^ q) (Nat.mul_le_mul_left 4 hA4_le)
        have h2 : 4 * q ^ 4 * (64 * q ^ 3 * 5 ^ q) = 256 * q ^ 7 * 5 ^ q := by
          have hq7 : q ^ 4 * q ^ 3 = q ^ 7 := (Nat.pow_add q 4 3).symm
          calc 4 * q ^ 4 * (64 * q ^ 3 * 5 ^ q) = (4 * 64) * (q ^ 4 * q ^ 3) * 5 ^ q := by ac_rfl
            _ = 256 * q ^ 7 * 5 ^ q := by rw [hq7]
        have hq712 : q ^ 7 ≤ q ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : 256 * q ^ 7 * 5 ^ q ≤ 4096 * q ^ 12 * 5 ^ q :=
          Nat.mul_le_mul_right (5 ^ q) (Nat.mul_le_mul (by omega) hq712)
        omega
      dsimp only [U_tup]
      change (4 * ((A'.length : Int) * ((A'.length : Int) * ((A'.length : Int) * ((A'.length : Int) *
        (64 * ((q ^ 3 : Nat) : Int) * ((5 ^ q : Nat) : Int))))))) * 1 ≤
        1 * ((1 * (1 * (1 * (1 * (1 * E)))) : Nat) : Int)
      have hcast : ((4 * (A'.length * A'.length * A'.length * A'.length) * (64 * q ^ 3 * 5 ^ q) : Nat) : Int) ≤ (E : Int) :=
        Int.ofNat_le.mpr hnum_le
      simp only [Int.natCast_mul, Int.natCast_one] at hcast ⊢; grind
    exact QRat.le_trans hcomb hfin_ub
  -- Contradiction: `3 ≤ 3 * |A'|⁴ ≤ 4 * FS ≤ 1`!
  have hcontra := QRat.le_trans hFS_lb hFS_ub
  change ((3 * A'.length ^ 4 : Nat) : Int) * 1 ≤ 1 * 1 at hcontra
  have hA4_pos : 1 ≤ A'.length ^ 4 := Nat.pow_pos hApos
  omega

/-! ### Section 5: Dirichlet Progression + 6-Isomorphism Induction + Graph-Invertibility Crown -/

/-- **Exact Linear-Piece Extraction Theorem (`phase_graph_to_linear_piece`):**
    Given a prime `P ≥ 128`, a nonempty phase graph `{(h, φ h) : h ∈ H} ⊆ [0, P)²` with
    high additive energy `|H|³ ≤ K_E * modEnergy P H φ`, and target progression length `L`
    satisfying `2 * G ≤ L + 1` and `32 * K_E * (64 * L) ^ (16 * G * G) < 24 * |H|`
    (where `G = 4864 * (2^42 * K_E^10)^12`), produces:
    - base point `(h₀, u₀) ∈ [0, P)²`,
    - **guaranteed nonzero** step `1 ≤ w₁ < P` (automatically invertible mod prime `P`!) and `w₂ < P`,
    - a `Nodup` subset `S_lin ⊆ [0, L]` of size `L + 1 ≤ G * |S_lin|` (`|S_lin| ≥ 2`),
    such that for EVERY `s ∈ S_lin`:
      `(h₀ + s * w₁) % P ∈ H` AND `φ ((h₀ + s * w₁) % P) = (u₀ + s * w₂) % P`! -/
theorem phase_graph_to_linear_piece {P K_E L : Nat}
    (_hP_prime : IsPrimeNat P) (hP128 : 128 ≤ P) (hK_E : 1 ≤ K_E)
    (H : FSet Nat) (φ : Nat → Nat)
    (hH_pos : 0 < H.card)
    (hH_lt : ∀ h, h ∈ H → h < P) (hφ_lt : ∀ h, h ∈ H → φ h < P)
    (henergy : H.card ^ 3 ≤ K_E * modEnergy P H φ)
    (hL_pos : 1 ≤ L)
    (hL_lb : 2 * (4864 * (2 ^ 42 * K_E ^ 10) ^ 12) ≤ L + 1)
    (hL_ub : 32 * K_E * (64 * L) ^ (16 * (4864 * (2 ^ 42 * K_E ^ 10) ^ 12) * (4864 * (2 ^ 42 * K_E ^ 10) ^ 12)) < 24 * H.card) :
    let G := 4864 * (2 ^ 42 * K_E ^ 10) ^ 12
    ∃ (h₀ u₀ w₁ w₂ : Nat) (S_lin : List Nat),
      h₀ < P ∧ u₀ < P ∧ 1 ≤ w₁ ∧ w₁ < P ∧ w₂ < P ∧
      S_lin.Nodup ∧ (∀ s ∈ S_lin, s ≤ L) ∧
      L + 1 ≤ G * S_lin.length ∧
      ∀ s ∈ S_lin, (h₀ + s * w₁) % P ∈ H ∧ φ ((h₀ + s * w₁) % P) = (u₀ + s * w₂) % P := by
  dsimp only
  let K_doub := 2 ^ 42 * K_E ^ 10
  let K₆ := K_doub ^ 12
  let G := 4864 * K₆
  have hK₆_pos : 1 ≤ K₆ := Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  have hG_pos : 1 ≤ G := by dsimp only [G]; omega
  -- Step 1: BSG + Plünnecke–Ruzsa in `ℤ²`.
  obtain ⟨Γ₀, hΓ₀_sub, hΓ₀_dens, h6diff⟩ :=
    bsg_plunnecke_6diff_bound (by omega : 0 < P) H φ K_E hH_pos hK_E hH_lt hφ_lt henergy
  have hΓ₀_pos : 0 < Γ₀.card := by
    by_cases h0 : Γ₀.card = 0
    · rw [h0, Nat.mul_zero] at hΓ₀_dens; omega
    · omega
  have hΓ₀_box : ∀ z, z ∈ Γ₀ → 0 ≤ z.1 ∧ z.1 < (P : Int) ∧ 0 ≤ z.2 ∧ z.2 < (P : Int) := by
    intro z hz
    rcases FSet.mem_image.mp (hΓ₀_sub z hz) with ⟨(h : Nat), hh, rfl⟩
    have hhP := hH_lt h hh; have hφP := hφ_lt h hh; omega
  -- Step 2: Ruzsa 6-Modeling into `ℤ/qℤ`.
  obtain ⟨q, Γ₁, ψ, hq_prime, hq_128, hq_24Γ, hΓ₁_sub, hΓ₁_dens, hq_ub, hψ_lt, hψ_iso⟩ :=
    ruzsa_6_modeling hP128 Γ₀ K₆ hΓ₀_pos hK₆_pos hΓ₀_box h6diff
  have hΓ₁_pos : 0 < Γ₁.card := by
    by_cases h0 : Γ₁.card = 0
    · rw [h0, Nat.mul_zero] at hΓ₁_dens; omega
    · omega
  -- `ψ` is injective on `Γ₁` (by padding 5 copies of a fixed `z_* ∈ Γ₁` in `hψ_iso`)!
  have hψ_inj : ∀ x y : Int × Int, x ∈ Γ₁ → y ∈ Γ₁ → ψ x = ψ y → x = y := by
    intro x y hx hy hxy
    have hmod : (ψ x + ψ x + ψ x + ψ x + ψ x + ψ x) % q = (ψ y + ψ x + ψ x + ψ x + ψ x + ψ x) % q := by rw [hxy]
    have hpair := (hψ_iso x x x x x x y x x x x x hx hx hx hx hx hx hy hx hx hx hx hx).mp hmod
    exact Prod.ext (by omega) (by omega)
  let A' : List Nat := Γ₁.elems.map ψ
  have hA'_nd : A'.Nodup := by
    dsimp only [A']
    have haux : ∀ l : List (Int × Int), l.Nodup → (∀ z ∈ l, z ∈ Γ₁) → (l.map ψ).Nodup := by
      intro l hnd hsub; induction l with
      | nil => simp
      | cons a as ih =>
        have hc := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hc.2 (fun z hz => hsub z (by simp [hz]))⟩
        rw [List.mem_map] at hm; obtain ⟨b, hb, hba⟩ := hm
        have heq := hψ_inj b a (hsub b (by simp [hb])) (hsub a (by simp)) hba
        subst heq; exact hc.1 hb
    exact haux Γ₁.elems Γ₁.nodup (fun _ h => h)
  have hA'_len : A'.length = Γ₁.card := List.length_map ..
  have hA'_lt : ∀ a ∈ A', a < q := by
    intro a ha; rw [List.mem_map] at ha; obtain ⟨z, hz, rfl⟩ := ha; exact hψ_lt z hz
  -- Step 3: Bogolyubov `B(Λ, q / 64) ⊆ 2A' - 2A'` with `|Λ| ≤ 16 G²`.
  obtain ⟨Λ, hΛ_len, hBogo⟩ := bogolyubov_2A_sub_2A hq_128 hG_pos A' hA'_nd hA'_lt
    (by rw [hA'_len]; exact hΓ₁_pos) (by rw [hA'_len]; exact hq_ub)
  -- Step 4: Multidimensional Dirichlet via `bohr_pigeonhole_lower` produces nonzero `r ∈ [1, q)` with
  -- `{0, r, ..., Lr} ⊆ B(Λ, q / 64) ⊆ 2A' - 2A'`!
  have hpow_lt_q : (64 * L) ^ (16 * G * G) < q := by
    change 32 * K_E * (64 * L) ^ (16 * G * G) < 24 * H.card at hL_ub
    have h1 : 24 * H.card ≤ 24 * (32 * K_E * Γ₀.card) := Nat.mul_le_mul_left 24 hΓ₀_dens
    have h2 : 32 * K_E * (24 * Γ₀.card) < 32 * K_E * q := Nat.mul_lt_mul_of_pos_left hq_24Γ (by omega)
    have h3 : 32 * K_E * (64 * L) ^ (16 * G * G) < 32 * K_E * q := by
      have : 24 * (32 * K_E * Γ₀.card) = 32 * K_E * (24 * Γ₀.card) := by grind
      omega
    exact Nat.lt_of_mul_lt_mul_left h3
  have h64L_le_q : 64 * L ≤ q := by
    have hge1 : 1 ≤ 16 * G * G := Nat.mul_pos (Nat.mul_pos (by omega) hG_pos) hG_pos
    have hp : (64 * L) ^ 1 ≤ (64 * L) ^ (16 * G * G) := Nat.pow_le_pow_right (by omega) hge1
    simp only [Nat.pow_one] at hp
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt hp hpow_lt_q)
  let ρ := q / (64 * L)
  have hq_le_k : q ≤ (64 * L) * (ρ + 1) := by
    dsimp only [ρ]
    have hd := Nat.div_add_mod q (64 * L)
    have hr := Nat.mod_lt q (by omega : 0 < 64 * L)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hbohr_ge := bohr_pigeonhole_lower (by omega : 0 < q) Λ ρ (by omega : 0 < 64 * L) hq_le_k
  have hbohr_ge2 : 2 ≤ (bohrList q Λ ρ).length := by
    have hpow_le : (64 * L) ^ Λ.length ≤ (64 * L) ^ (16 * G * G) :=
      Nat.pow_le_pow_right (by omega) hΛ_len
    by_cases hle1 : (bohrList q Λ ρ).length ≤ 1
    · have h1 := Nat.mul_le_mul_left ((64 * L) ^ Λ.length) hle1
      rw [Nat.mul_one] at h1; omega
    · omega
  -- Extract nonzero `r ∈ bohrList q Λ ρ` (`1 ≤ r < q`)!
  have hex_r : ∃ r : Nat, 1 ≤ r ∧ r < q ∧ inBohr q Λ ρ r = true := by
    cases hbl : bohrList q Λ ρ with
    | nil => rw [hbl] at hbohr_ge2; simp at hbohr_ge2
    | cons r₁ rest =>
      cases rest with
      | nil => rw [hbl] at hbohr_ge2; simp at hbohr_ge2
      | cons r₂ tail =>
        have hnd := bohrList_nodup q Λ ρ
        rw [hbl] at hnd
        have hne : r₁ ≠ r₂ := by
          have hc := List.nodup_cons.mp hnd; intro heq; subst heq; exact hc.1 (by simp)
        by_cases hr10 : r₁ = 0
        · have hr2_mem : r₂ ∈ bohrList q Λ ρ := by rw [hbl]; simp
          rcases mem_bohrList_iff.mp hr2_mem with ⟨h2lt, h2b⟩
          exact ⟨r₂, by omega, h2lt, h2b⟩
        · have hr1_mem : r₁ ∈ bohrList q Λ ρ := by rw [hbl]; simp
          rcases mem_bohrList_iff.mp hr1_mem with ⟨h1lt, h1b⟩
          exact ⟨r₁, by omega, h1lt, h1b⟩
  obtain ⟨r, hr1, hrq, hr_bohr⟩ := hex_r
  -- For EVERY `t ≤ L`, `(t * r) % q ∈ B(Λ, q / 64) ⊆ 2A' - 2A'`!
  have htr_bohr : ∀ t ≤ L, inBohr q Λ (q / 64) ((t * r) % q) = true := by
    intro t htL
    rw [inBohr_iff]; intro γ hγ
    have hγr : distMod q (γ * r) ≤ ρ := (inBohr_iff q Λ ρ r).mp hr_bohr γ hγ
    have hmul_dist : distMod q (γ * ((t * r) % q)) ≤ t * distMod q (γ * r) := by
      have hm : (γ * ((t * r) % q)) % q = (t * (γ * r)) % q := by
        calc (γ * ((t * r) % q)) % q = (γ * (t * r)) % q := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (t * (γ * r)) % q := by congr 1; grind
      have hdm : distMod q (γ * ((t * r) % q)) = distMod q (t * (γ * r)) := by unfold distMod; rw [hm]
      rw [hdm]
      -- Induction on `t`: `distMod q (t * u) ≤ t * distMod q u`!
      have hind : ∀ m u : Nat, distMod q (m * u) ≤ m * distMod q u := by
        intro m u; induction m with
        | zero => simp [distMod_zero]
        | succ k ihk =>
          rw [Nat.succ_mul]
          have h1 := distMod_addMod_le (by omega : 0 < q) (k * u) u
          unfold addMod at h1; rw [distMod_mod] at h1
          have h2 : (k + 1) * distMod q u = k * distMod q u + distMod q u := by rw [Nat.add_mul, Nat.one_mul]
          omega
      exact hind t (γ * r)
    have hLρ : t * ρ ≤ q / 64 := by
      have h1 : t * ρ ≤ L * ρ := Nat.mul_le_mul_right ρ htL
      have h2 : (L * ρ) * 64 ≤ q := by
        dsimp only [ρ]; have h := Nat.mul_div_le q (64 * L); grind
      have h3 : L * ρ ≤ q / 64 := (Nat.le_div_iff_mul_le (by omega)).mpr h2
      omega
    exact Nat.le_trans hmul_dist (Nat.le_trans (Nat.mul_le_mul_left t hγr) hLρ)
  -- Lift each `t ≤ L` to a 4-tuple `(a_t, b_t, c_t, d_t) ∈ Γ₁⁴` with `ψ(a_t) + ψ(b_t) ≡ ψ(c_t) + ψ(d_t) + t*r (mod q)`!
  have hlift_ex : ∀ t : Nat, ∃ p : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int),
      t ≤ L → p.1 ∈ Γ₁ ∧ p.2.1 ∈ Γ₁ ∧ p.2.2.1 ∈ Γ₁ ∧ p.2.2.2 ∈ Γ₁ ∧
      (ψ p.1 + ψ p.2.1) % q = (ψ p.2.2.1 + ψ p.2.2.2 + (t * r) % q) % q := by
    intro t
    by_cases ht : t ≤ L
    · obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, heq⟩ :=
        hBogo ((t * r) % q) (Nat.mod_lt _ (by omega)) (htr_bohr t ht)
      rw [List.mem_map] at ha₁ ha₂ ha₃ ha₄
      obtain ⟨z₁, hz₁, rfl⟩ := ha₁; obtain ⟨z₂, hz₂, rfl⟩ := ha₂
      obtain ⟨z₃, hz₃, rfl⟩ := ha₃; obtain ⟨z₄, hz₄, rfl⟩ := ha₄
      exact ⟨(z₁, z₂, z₃, z₄), fun _ => ⟨hz₁, hz₂, hz₃, hz₄, heq⟩⟩
    · exact ⟨((0, 0), (0, 0), (0, 0), (0, 0)), fun h => absurd h ht⟩
  let rep4 : Nat → (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) :=
    fun t => Classical.choose (hlift_ex t)
  have hrep4 : ∀ t ≤ L,
      (rep4 t).1 ∈ Γ₁ ∧ (rep4 t).2.1 ∈ Γ₁ ∧ (rep4 t).2.2.1 ∈ Γ₁ ∧ (rep4 t).2.2.2 ∈ Γ₁ ∧
      (ψ (rep4 t).1 + ψ (rep4 t).2.1) % q = (ψ (rep4 t).2.2.1 + ψ (rep4 t).2.2.2 + (t * r) % q) % q :=
    fun t ht => Classical.choose_spec (hlift_ex t) ht
  let vVec : Nat → Int × Int := fun t =>
    ((rep4 t).1.1 + (rep4 t).2.1.1 - (rep4 t).2.2.1.1 - (rep4 t).2.2.2.1,
     (rep4 t).1.2 + (rep4 t).2.1.2 - (rep4 t).2.2.1.2 - (rep4 t).2.2.2.2)
  -- Step 5: Exact 6-isomorphism step-induction: `vVec t = (t * (vVec 1).1, t * (vVec 1).2)` for ALL `t ≤ L`!
  have hvVec_lin : ∀ t ≤ L, vVec t = ((t : Int) * (vVec 1).1, (t : Int) * (vVec 1).2) := by
    intro t; induction t with
    | zero =>
      intro _
      have r0 := hrep4 0 (by omega)
      have hmod0 : (ψ (rep4 0).1 + ψ (rep4 0).2.1 + ψ (rep4 0).1 + ψ (rep4 0).1 + ψ (rep4 0).1 + ψ (rep4 0).1) % q =
          (ψ (rep4 0).2.2.1 + ψ (rep4 0).2.2.2 + ψ (rep4 0).1 + ψ (rep4 0).1 + ψ (rep4 0).1 + ψ (rep4 0).1) % q := by
        have h0 := r0.2.2.2.2
        simp only [Nat.zero_mul, Nat.zero_mod, Nat.add_zero] at h0
        have hpad : ∀ a b c : Nat, a % q = b % q → (a + c) % q = (b + c) % q := by
          intro a b c h; rw [Nat.add_mod, h, ← Nat.add_mod]
        exact hpad _ _ _ (hpad _ _ _ (hpad _ _ _ (hpad _ _ _ h0)))
      have heq0 := (hψ_iso (rep4 0).1 (rep4 0).2.1 (rep4 0).1 (rep4 0).1 (rep4 0).1 (rep4 0).1
        (rep4 0).2.2.1 (rep4 0).2.2.2 (rep4 0).1 (rep4 0).1 (rep4 0).1 (rep4 0).1
        r0.1 r0.2.1 r0.1 r0.1 r0.1 r0.1 r0.2.2.1 r0.2.2.2.1 r0.1 r0.1 r0.1 r0.1).mp hmod0
      apply Prod.ext <;> dsimp only [vVec] <;> omega
    | succ m ihm =>
      intro hmL
      have rm := hrep4 m (by omega)
      have rm1 := hrep4 (m + 1) hmL
      have r1 := hrep4 1 hL_pos
      have ih_m := ihm (by omega)
      -- 6-element congruence: `a_{m+1}+b_{m+1}+c_m+d_m+c_1+d_1 ≡ c_{m+1}+d_{m+1}+a_m+b_m+a_1+b_1 (mod q)`!
      have h6mod : (ψ (rep4 (m + 1)).1 + ψ (rep4 (m + 1)).2.1 + ψ (rep4 m).2.2.1 + ψ (rep4 m).2.2.2 +
          ψ (rep4 1).2.2.1 + ψ (rep4 1).2.2.2) % q =
          (ψ (rep4 (m + 1)).2.2.1 + ψ (rep4 (m + 1)).2.2.2 + ψ (rep4 m).1 + ψ (rep4 m).2.1 +
          ψ (rep4 1).1 + ψ (rep4 1).2.1) % q := by
        have hA : (ψ (rep4 (m + 1)).1 + ψ (rep4 (m + 1)).2.1) % q =
            (ψ (rep4 (m + 1)).2.2.1 + ψ (rep4 (m + 1)).2.2.2 + (m + 1) * r) % q := by
          rw [rm1.2.2.2.2, Nat.add_mod_mod]
        have hB : (ψ (rep4 m).1 + ψ (rep4 m).2.1) % q =
            (ψ (rep4 m).2.2.1 + ψ (rep4 m).2.2.2 + m * r) % q := by
          rw [rm.2.2.2.2, Nat.add_mod_mod]
        have hC : (ψ (rep4 1).1 + ψ (rep4 1).2.1) % q =
            (ψ (rep4 1).2.2.1 + ψ (rep4 1).2.2.2 + 1 * r) % q := by
          rw [r1.2.2.2.2, Nat.add_mod_mod]
        have hadd3 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Nat, a₁ % q = a₂ % q → b₁ % q = b₂ % q → c₁ % q = c₂ % q →
            (a₁ + b₁ + c₁) % q = (a₂ + b₂ + c₂) % q := by
          intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc
          rw [Nat.add_mod (a₁ + b₁), Nat.add_mod a₁ b₁, ha, hb, hc, ← Nat.add_mod a₂ b₂, ← Nat.add_mod]
        have h1 := hadd3 _ _ (ψ (rep4 m).2.2.1 + ψ (rep4 m).2.2.2) (ψ (rep4 m).2.2.1 + ψ (rep4 m).2.2.2)
          (ψ (rep4 1).2.2.1 + ψ (rep4 1).2.2.2) (ψ (rep4 1).2.2.1 + ψ (rep4 1).2.2.2) hA rfl rfl
        have h2 := hadd3 (ψ (rep4 (m + 1)).2.2.1 + ψ (rep4 (m + 1)).2.2.2) (ψ (rep4 (m + 1)).2.2.1 + ψ (rep4 (m + 1)).2.2.2)
          _ _ _ _ rfl hB hC
        have h3 : ((ψ (rep4 (m + 1)).2.2.1 + ψ (rep4 (m + 1)).2.2.2 + (m + 1) * r) +
            (ψ (rep4 m).2.2.1 + ψ (rep4 m).2.2.2) + (ψ (rep4 1).2.2.1 + ψ (rep4 1).2.2.2)) =
            ((ψ (rep4 (m + 1)).2.2.1 + ψ (rep4 (m + 1)).2.2.2) +
             (ψ (rep4 m).2.2.1 + ψ (rep4 m).2.2.2 + m * r) +
             (ψ (rep4 1).2.2.1 + ψ (rep4 1).2.2.2 + 1 * r)) := by
          rw [Nat.add_mul]; omega
        have hl_assoc : ψ (rep4 (m + 1)).1 + ψ (rep4 (m + 1)).2.1 + ψ (rep4 m).2.2.1 + ψ (rep4 m).2.2.2 +
            ψ (rep4 1).2.2.1 + ψ (rep4 1).2.2.2 =
            (ψ (rep4 (m + 1)).1 + ψ (rep4 (m + 1)).2.1) + (ψ (rep4 m).2.2.1 + ψ (rep4 m).2.2.2) +
            (ψ (rep4 1).2.2.1 + ψ (rep4 1).2.2.2) := by omega
        have hr_assoc : ψ (rep4 (m + 1)).2.2.1 + ψ (rep4 (m + 1)).2.2.2 + ψ (rep4 m).1 + ψ (rep4 m).2.1 +
            ψ (rep4 1).1 + ψ (rep4 1).2.1 =
            (ψ (rep4 (m + 1)).2.2.1 + ψ (rep4 (m + 1)).2.2.2) + (ψ (rep4 m).1 + ψ (rep4 m).2.1) +
            (ψ (rep4 1).1 + ψ (rep4 1).2.1) := by omega
        rw [hl_assoc, hr_assoc, h1, h2, h3]
      have hstep := (hψ_iso (rep4 (m + 1)).1 (rep4 (m + 1)).2.1 (rep4 m).2.2.1 (rep4 m).2.2.2 (rep4 1).2.2.1 (rep4 1).2.2.2
        (rep4 (m + 1)).2.2.1 (rep4 (m + 1)).2.2.2 (rep4 m).1 (rep4 m).2.1 (rep4 1).1 (rep4 1).2.1
        rm1.1 rm1.2.1 rm.2.2.1 rm.2.2.2.1 r1.2.2.1 r1.2.2.2.1
        rm1.2.2.1 rm1.2.2.2.1 rm.1 rm.2.1 r1.1 r1.2.1).mp h6mod
      have hih1 : (vVec m).1 = (m : Int) * (vVec 1).1 := congrArg Prod.fst ih_m
      have hih2 : (vVec m).2 = (m : Int) * (vVec 1).2 := congrArg Prod.snd ih_m
      apply Prod.ext
      · dsimp only [vVec] at hih1 ⊢; simp only [Int.natCast_add, Int.natCast_one]; grind
      · dsimp only [vVec] at hih2 ⊢; simp only [Int.natCast_add, Int.natCast_one]; grind
  -- Step 6: Translate averaging over `x₀ ∈ [0, q)` gives `T_x₀ = {t ∈ [0, L] : (x₀ + t * r) % q ∈ A'}`
  -- with `|T_x₀| ≥ (L + 1) * |A'| / q ≥ (L + 1) / G ≥ 2`!
  let hitCount : Nat → Nat := fun x₀ => ((List.range (L + 1)).filter (fun t => decide ((x₀ + t * r) % q ∈ A'))).length
  have hsum_hits : natSum (List.range q) hitCount = (L + 1) * A'.length := by
    have h1 : ∀ x₀, hitCount x₀ = natSum (List.range (L + 1)) (fun t => if (x₀ + t * r) % q ∈ A' then 1 else 0) := by
      intro x₀; dsimp only [hitCount]
      have hgen : ∀ l : List Nat, (l.filter (fun t => decide ((x₀ + t * r) % q ∈ A'))).length =
          natSum l (fun t => if (x₀ + t * r) % q ∈ A' then 1 else 0) := by
        intro l; induction l with
        | nil => simp [natSum]
        | cons t ts ih =>
          simp only [List.filter_cons, natSum]
          by_cases hm : (x₀ + t * r) % q ∈ A'
          · simp [hm, ih]; omega
          · simp [hm, ih]
      exact hgen (List.range (L + 1))
    have hcongr : ∀ (l : List Nat) (f g : Nat → Nat), (∀ u ∈ l, f u = g u) → natSum l f = natSum l g := by
      intro l f g h; induction l with
      | nil => rfl
      | cons u us ih => simp only [natSum, h u (by simp), ih (fun v hv => h v (by simp [hv]))]
    have hswap : ∀ (l₁ l₂ : List Nat) (g : Nat → Nat → Nat),
        natSum l₁ (fun a => natSum l₂ (fun b => g a b)) = natSum l₂ (fun b => natSum l₁ (fun a => g a b)) := by
      intro l₁; induction l₁ with
      | nil =>
        intro l₂ g; simp only [natSum]
        induction l₂ with
        | nil => rfl
        | cons b bs ihb => simp only [natSum, ← ihb]
      | cons a as iha =>
        intro l₂ g; simp only [natSum, iha]
        have hadd : ∀ (l : List Nat) (f₁ f₂ : Nat → Nat), natSum l (fun b => f₁ b + f₂ b) = natSum l f₁ + natSum l f₂ := by
          intro l f₁ f₂; induction l with
          | nil => rfl
          | cons b bs ihb => simp only [natSum, ihb]; omega
        rw [← hadd]
    rw [hcongr (List.range q) hitCount _ (fun x₀ _ => h1 x₀), hswap]
    have hinner : ∀ t ∈ List.range (L + 1),
        natSum (List.range q) (fun x₀ => if (x₀ + t * r) % q ∈ A' then 1 else 0) = A'.length := by
      intro t _
      have hfil : natSum (List.range q) (fun x₀ => if (x₀ + t * r) % q ∈ A' then 1 else 0) =
          ((List.range q).filter (fun x₀ => decide ((x₀ + t * r) % q ∈ A'))).length := by
        have hgen : ∀ l : List Nat, natSum l (fun x₀ => if (x₀ + t * r) % q ∈ A' then 1 else 0) =
            (l.filter (fun x₀ => decide ((x₀ + t * r) % q ∈ A'))).length := by
          intro l; induction l with
          | nil => simp [natSum]
          | cons u us ih =>
            simp only [List.filter_cons, natSum]
            by_cases hm : (u + t * r) % q ∈ A'
            · simp [hm, ih]; omega
            · simp [hm, ih]
        exact hgen (List.range q)
      rw [hfil]
      have hle1 := length_le_of_inj_into (l₁ := (List.range q).filter (fun x₀ => decide ((x₀ + t * r) % q ∈ A'))) (l₂ := A')
        (fun x₀ => (x₀ + t * r) % q)
        (List.Pairwise.filter _ List.nodup_range)
        (fun x₀ hx₀ => by simpa using (List.mem_filter.mp hx₀).2)
        (fun x₁ hx₁ x₂ hx₂ heq => by
          have h1lt := List.mem_range.mp (List.mem_filter.mp hx₁).1
          have h2lt := List.mem_range.mp (List.mem_filter.mp hx₂).1
          exact addMod_cancel_right (by omega : 0 < q) h1lt h2lt (t * r) heq)
      have hle2 := length_le_of_inj_into (l₁ := A') (l₂ := (List.range q).filter (fun x₀ => decide ((x₀ + t * r) % q ∈ A')))
        (fun a => subMod q a (t * r)) hA'_nd
        (fun a ha => by
          rw [List.mem_filter, List.mem_range]
          refine ⟨subMod_lt (by omega) _ _, ?_⟩
          have hcan := addMod_subMod_cancel (by omega : 0 < q) (hA'_lt a ha) (t * r)
          change decide (addMod q (subMod q a (t * r)) (t * r) ∈ A') = true
          rw [hcan]; simpa using ha)
        (fun a₁ ha₁ a₂ ha₂ heq => by
          have h1 := addMod_subMod_cancel (by omega : 0 < q) (hA'_lt a₁ ha₁) (t * r)
          have h2 := addMod_subMod_cancel (by omega : 0 < q) (hA'_lt a₂ ha₂) (t * r)
          rw [← h1, ← h2, heq])
      omega
    rw [hcongr (List.range (L + 1)) _ (fun _ => A'.length) hinner]
    have hconst : ∀ (l : List Nat) (c : Nat), natSum l (fun _ => c) = l.length * c := by
      intro l c; induction l with
      | nil => simp [natSum]
      | cons _ ts ih => simp only [natSum, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega
    rw [hconst, List.length_range]
  obtain ⟨x₀, _, hx₀_pig⟩ := natSum_pigeonhole (List.range q) (by rw [List.length_range]; omega) hitCount
  rw [List.length_range, hsum_hits] at hx₀_pig
  let T := (List.range (L + 1)).filter (fun t => decide ((x₀ + t * r) % q ∈ A'))
  have hT_nd : T.Nodup := List.Pairwise.filter _ List.nodup_range
  have hT_dens : L + 1 ≤ G * T.length := by
    have h1 : (L + 1) * A'.length ≤ (G * A'.length) * T.length :=
      Nat.le_trans hx₀_pig (Nat.mul_le_mul_right T.length (by rw [hA'_len]; exact hq_ub))
    have h2 : (L + 1) * A'.length ≤ (G * T.length) * A'.length := by grind
    exact Nat.le_of_mul_le_mul_right h2 (by rw [hA'_len]; exact hΓ₁_pos)
  have hT_ge2 : 2 ≤ T.length := by
    change 2 * G ≤ L + 1 at hL_lb
    by_cases hle1 : T.length ≤ 1
    · have hm : G * T.length ≤ G * 1 := Nat.mul_le_mul_left G hle1
      rw [Nat.mul_one] at hm; omega
    · omega
  -- Let `t₀` be the minimum element of `T`!
  have hex_min : ∃ t₀ ∈ T, ∀ t ∈ T, t₀ ≤ t := by
    have hgen : ∀ l : List Nat, l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, m ≤ x := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons a as ih =>
        intro _
        cases as with
        | nil => exact ⟨a, by simp, fun x hx => by simp at hx; omega⟩
        | cons b bs =>
          obtain ⟨m, hm, hle⟩ := ih (by simp)
          by_cases ham : a ≤ m
          · refine ⟨a, by simp, fun x hx => ?_⟩
            simp only [List.mem_cons] at hx
            rcases hx with hxa | hxb | h2
            · subst hxa; exact Nat.le_refl x
            · subst hxb; exact Nat.le_trans ham (hle x (by simp))
            · exact Nat.le_trans ham (hle x (by simp [h2]))
          · refine ⟨m, by simp [hm], fun x hx => ?_⟩
            simp only [List.mem_cons] at hx
            rcases hx with hxa | hxb | h2
            · subst hxa; omega
            · subst hxb; exact hle x (by simp)
            · exact hle x (by simp [h2])
    exact hgen T (fun h => by rw [h] at hT_ge2; simp at hT_ge2)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hex_min
  have ht₀_A' : (x₀ + t₀ * r) % q ∈ A' := by simpa using (List.mem_filter.mp ht₀_mem).2
  rw [List.mem_map] at ht₀_A'
  obtain ⟨z₀, hz₀_Γ₁, hz₀_ψ⟩ := ht₀_A'
  -- Also find a SECOND element `t₁ ∈ T` with `t₁ > t₀` (for the Graph Miracle)!
  have hex_t₁ : ∃ t₁ ∈ T, t₀ < t₁ := by
    cases hTeq : T with
    | nil => rw [hTeq] at hT_ge2; simp at hT_ge2
    | cons a rest =>
      cases rest with
      | nil => rw [hTeq] at hT_ge2; simp at hT_ge2
      | cons b _ =>
        have hnd' := hT_nd; rw [hTeq] at hnd'
        have hne : a ≠ b := by have hc := List.nodup_cons.mp hnd'; intro h; subst h; exact hc.1 (by simp)
        have haT : a ∈ T := by rw [hTeq]; simp
        have hbT : b ∈ T := by rw [hTeq]; simp
        have ha_ge := ht₀_min a haT; have hb_ge := ht₀_min b hbT
        by_cases ha0 : a = t₀
        · exact ⟨b, by simp, by omega⟩
        · exact ⟨a, by simp, by omega⟩
  obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ := hex_t₁
  -- Key 3-isomorphism lift: for EVERY `t ∈ T`, letting `s = t - t₀ ≤ L`, `z₀ + s • vVec 1 ∈ Γ₁`!
  have hshift_in_Γ₁ : ∀ t ∈ T, (z₀.1 + ((t - t₀ : Nat) : Int) * (vVec 1).1,
      z₀.2 + ((t - t₀ : Nat) : Int) * (vVec 1).2) ∈ Γ₁ := by
    intro t ht
    have htL : t ≤ L := by have := List.mem_range.mp (List.mem_filter.mp ht).1; omega
    have ht_ge : t₀ ≤ t := ht₀_min t ht
    let s := t - t₀
    have hsL : s ≤ L := by omega
    have ht_A' : (x₀ + t * r) % q ∈ A' := by simpa using (List.mem_filter.mp ht).2
    rw [List.mem_map] at ht_A'
    obtain ⟨z_t, hz_t_Γ₁, hz_t_ψ⟩ := ht_A'
    have rs := hrep4 s hsL
    -- Check 3-sum congruence (padded to 6 with 3 copies of `z₀`):
    -- `ψ z_t + ψ c_s + ψ d_s ≡ ψ z₀ + ψ a_s + ψ b_s (mod q)`!
    have h6mod : (ψ z_t + ψ (rep4 s).2.2.1 + ψ (rep4 s).2.2.2 + ψ z₀ + ψ z₀ + ψ z₀) % q =
        (ψ z₀ + ψ (rep4 s).1 + ψ (rep4 s).2.1 + ψ z₀ + ψ z₀ + ψ z₀) % q := by
      have h3 : (ψ z_t + (ψ (rep4 s).2.2.1 + ψ (rep4 s).2.2.2)) % q =
          (ψ z₀ + (ψ (rep4 s).1 + ψ (rep4 s).2.1)) % q := by
        rw [Nat.add_mod (ψ z₀), rs.2.2.2.2, hz₀_ψ, hz_t_ψ]
        have hts : t = t₀ + s := by omega
        rw [hts, Nat.add_mul]
        calc ((x₀ + (t₀ * r + s * r)) % q + (ψ (rep4 s).2.2.1 + ψ (rep4 s).2.2.2)) % q
            = (x₀ + t₀ * r + s * r + (ψ (rep4 s).2.2.1 + ψ (rep4 s).2.2.2)) % q := by
              rw [Nat.mod_add_mod]; congr 1; omega
          _ = ((x₀ + t₀ * r) % q % q + (ψ (rep4 s).2.2.1 + ψ (rep4 s).2.2.2 + (s * r) % q) % q) % q := by
              have h1 : ∀ a b c : Nat, (a % q % q + (b + c % q) % q) % q = (a + c + b) % q := by
                intro a b c
                calc (a % q % q + (b + c % q) % q) % q
                    = (a % q + (b + c % q) % q) % q := by rw [Nat.mod_mod]
                  _ = (a + (b + c % q)) % q := by rw [Nat.mod_add_mod, Nat.add_mod_mod]
                  _ = ((a + b) + c % q) % q := by congr 1; omega
                  _ = ((a + b) + c) % q := Nat.add_mod_mod ..
                  _ = (a + c + b) % q := by congr 1; omega
              exact (h1 (x₀ + t₀ * r) (ψ (rep4 s).2.2.1 + ψ (rep4 s).2.2.2) (s * r)).symm
      have hpad : ∀ a b c : Nat, a % q = b % q → (a + c) % q = (b + c) % q := by
        intro a b c h; rw [Nat.add_mod, h, ← Nat.add_mod]
      have hl : ψ z_t + ψ (rep4 s).2.2.1 + ψ (rep4 s).2.2.2 + ψ z₀ + ψ z₀ + ψ z₀ =
          (ψ z_t + (ψ (rep4 s).2.2.1 + ψ (rep4 s).2.2.2)) + (ψ z₀ + ψ z₀ + ψ z₀) := by omega
      have hr : ψ z₀ + ψ (rep4 s).1 + ψ (rep4 s).2.1 + ψ z₀ + ψ z₀ + ψ z₀ =
          (ψ z₀ + (ψ (rep4 s).1 + ψ (rep4 s).2.1)) + (ψ z₀ + ψ z₀ + ψ z₀) := by omega
      rw [hl, hr]; exact hpad _ _ _ h3
    have hpair := (hψ_iso z_t (rep4 s).2.2.1 (rep4 s).2.2.2 z₀ z₀ z₀
      z₀ (rep4 s).1 (rep4 s).2.1 z₀ z₀ z₀
      hz_t_Γ₁ rs.2.2.1 rs.2.2.2.1 hz₀_Γ₁ hz₀_Γ₁ hz₀_Γ₁
      hz₀_Γ₁ rs.1 rs.2.1 hz₀_Γ₁ hz₀_Γ₁ hz₀_Γ₁).mp h6mod
    have hv := hvVec_lin s hsL
    have hv1 : (vVec s).1 = (s : Int) * (vVec 1).1 := congrArg Prod.fst hv
    have hv2 : (vVec s).2 = (s : Int) * (vVec 1).2 := congrArg Prod.snd hv
    have hzt_eq : z_t = (z₀.1 + (s : Int) * (vVec 1).1, z₀.2 + (s : Int) * (vVec 1).2) := by
      apply Prod.ext
      · dsimp only [vVec] at hv1; grind
      · dsimp only [vVec] at hv2; grind
    rwa [← hzt_eq]
  -- **THE GRAPH MIRACLE:** `0 < |(vVec 1).1| < P`, so `w₁ := (((vVec 1).1 % P) + P) % P` satisfies `1 ≤ w₁ < P`!
  have hv1_nonzero_lt : 1 ≤ (vVec 1).1.natAbs ∧ (vVec 1).1.natAbs < P := by
    let s₁ := t₁ - t₀
    have hs₁_pos : 1 ≤ s₁ := by omega
    have hs₁_L : s₁ ≤ L := by have := List.mem_range.mp (List.mem_filter.mp ht₁_mem).1; omega
    have hs₁_lt_q : s₁ < q := by omega
    let z₁ : Int × Int := (z₀.1 + (s₁ : Int) * (vVec 1).1, z₀.2 + (s₁ : Int) * (vVec 1).2)
    have hz₁_Γ₁ : z₁ ∈ Γ₁ := hshift_in_Γ₁ t₁ ht₁_mem
    -- Show `z₁ ≠ z₀` because `ψ z₁ = (x₀ + t₁ * r) % q ≠ (x₀ + t₀ * r) % q = ψ z₀`!
    have hz₁_ne : z₁ ≠ z₀ := by
      intro heq
      -- Wait: even simpler! We know `z_t = z₁` has `ψ z₁ = (x₀ + t₁ * r) % q`!
      -- Re-extract `z_t` for `t₁` and compare via `hshift_in_Γ₁`'s uniqueness:
      have ht₁_A' : (x₀ + t₁ * r) % q ∈ A' := by simpa using (List.mem_filter.mp ht₁_mem).2
      rw [List.mem_map] at ht₁_A'
      obtain ⟨z₁', hz₁'_Γ₁, hz₁'_ψ⟩ := ht₁_A'
      -- Show `z₁' = z₁` by the exact same 3-isomorphism equation!
      have rs₁ := hrep4 s₁ hs₁_L
      have h6m : (ψ z₁' + ψ (rep4 s₁).2.2.1 + ψ (rep4 s₁).2.2.2 + ψ z₀ + ψ z₀ + ψ z₀) % q =
          (ψ z₀ + ψ (rep4 s₁).1 + ψ (rep4 s₁).2.1 + ψ z₀ + ψ z₀ + ψ z₀) % q := by
        have h3 : (ψ z₁' + (ψ (rep4 s₁).2.2.1 + ψ (rep4 s₁).2.2.2)) % q =
            (ψ z₀ + (ψ (rep4 s₁).1 + ψ (rep4 s₁).2.1)) % q := by
          rw [Nat.add_mod (ψ z₀), rs₁.2.2.2.2, hz₀_ψ, hz₁'_ψ]
          have hts : t₁ = t₀ + s₁ := by omega
          rw [hts, Nat.add_mul]
          calc ((x₀ + (t₀ * r + s₁ * r)) % q + (ψ (rep4 s₁).2.2.1 + ψ (rep4 s₁).2.2.2)) % q
              = (x₀ + t₀ * r + s₁ * r + (ψ (rep4 s₁).2.2.1 + ψ (rep4 s₁).2.2.2)) % q := by
                rw [Nat.mod_add_mod]; congr 1; omega
            _ = ((x₀ + t₀ * r) % q % q + (ψ (rep4 s₁).2.2.1 + ψ (rep4 s₁).2.2.2 + (s₁ * r) % q) % q) % q := by
                have h1 : ∀ a b c : Nat, (a % q % q + (b + c % q) % q) % q = (a + c + b) % q := by
                  intro a b c
                  calc (a % q % q + (b + c % q) % q) % q
                      = (a % q + (b + c % q) % q) % q := by rw [Nat.mod_mod]
                    _ = (a + (b + c % q)) % q := by rw [Nat.mod_add_mod, Nat.add_mod_mod]
                    _ = ((a + b) + c % q) % q := by congr 1; omega
                    _ = ((a + b) + c) % q := Nat.add_mod_mod ..
                    _ = (a + c + b) % q := by congr 1; omega
                exact (h1 (x₀ + t₀ * r) (ψ (rep4 s₁).2.2.1 + ψ (rep4 s₁).2.2.2) (s₁ * r)).symm
        have hpad : ∀ a b c : Nat, a % q = b % q → (a + c) % q = (b + c) % q := by
          intro a b c h; rw [Nat.add_mod, h, ← Nat.add_mod]
        have hl : ψ z₁' + ψ (rep4 s₁).2.2.1 + ψ (rep4 s₁).2.2.2 + ψ z₀ + ψ z₀ + ψ z₀ =
            (ψ z₁' + (ψ (rep4 s₁).2.2.1 + ψ (rep4 s₁).2.2.2)) + (ψ z₀ + ψ z₀ + ψ z₀) := by omega
        have hr : ψ z₀ + ψ (rep4 s₁).1 + ψ (rep4 s₁).2.1 + ψ z₀ + ψ z₀ + ψ z₀ =
            (ψ z₀ + (ψ (rep4 s₁).1 + ψ (rep4 s₁).2.1)) + (ψ z₀ + ψ z₀ + ψ z₀) := by omega
        rw [hl, hr]; exact hpad _ _ _ h3
      have hpair := (hψ_iso z₁' (rep4 s₁).2.2.1 (rep4 s₁).2.2.2 z₀ z₀ z₀
        z₀ (rep4 s₁).1 (rep4 s₁).2.1 z₀ z₀ z₀
        hz₁'_Γ₁ rs₁.2.2.1 rs₁.2.2.2.1 hz₀_Γ₁ hz₀_Γ₁ hz₀_Γ₁
        hz₀_Γ₁ rs₁.1 rs₁.2.1 hz₀_Γ₁ hz₀_Γ₁ hz₀_Γ₁).mp h6m
      have hv := hvVec_lin s₁ hs₁_L
      have hv1 : (vVec s₁).1 = (s₁ : Int) * (vVec 1).1 := congrArg Prod.fst hv
      have hv2 : (vVec s₁).2 = (s₁ : Int) * (vVec 1).2 := congrArg Prod.snd hv
      have hz₁'_eq : z₁' = z₁ := by
        apply Prod.ext
        · dsimp only [z₁, vVec] at hv1 ⊢; grind
        · dsimp only [z₁, vVec] at hv2 ⊢; grind
      rw [hz₁'_eq, heq, hz₀_ψ] at hz₁'_ψ
      -- So `(x₀ + t₀ * r) % q = (x₀ + t₁ * r) % q`, hence `q ∣ s₁ * r`!
      have hts : t₁ = t₀ + s₁ := by omega
      rw [hts, Nat.add_mul] at hz₁'_ψ
      have hsr0 : (s₁ * r) % q = 0 := by
        have h1 : addMod q ((s₁ * r) % q) (x₀ + t₀ * r) = addMod q 0 (x₀ + t₀ * r) := by
          unfold addMod; rw [Nat.mod_add_mod, Nat.zero_add, Nat.add_comm (s₁ * r), Nat.add_assoc]
          exact hz₁'_ψ.symm
        exact addMod_cancel_right (by omega : 0 < q) (Nat.mod_lt (s₁ * r) (by omega)) (by omega : 0 < q) (x₀ + t₀ * r) h1
      rcases prime_mod_mul_eq_zero hq_prime hsr0 with h1 | h2
      · rw [Nat.mod_eq_of_lt hs₁_lt_q] at h1; omega
      · rw [Nat.mod_eq_of_lt hrq] at h2; omega
    -- Both `z₀, z₁ ∈ Γ₁ ⊆ Γ₀ ⊆ graphLift H φ`, so `z₀ = (h₀, φ h₀)` and `z₁ = (h₁, φ h₁)` with `z₁ ≠ z₀` ⇒ `h₁ ≠ h₀`!
    rcases FSet.mem_image.mp (hΓ₀_sub z₀ (hΓ₁_sub z₀ hz₀_Γ₁)) with ⟨h₀', hh₀', hz₀_eq⟩
    rcases FSet.mem_image.mp (hΓ₀_sub z₁ (hΓ₁_sub z₁ hz₁_Γ₁)) with ⟨h₁', hh₁', hz₁_eq⟩
    have hh_ne : h₁' ≠ h₀' := by
      intro heq; subst heq; exact hz₁_ne (hz₁_eq.symm.trans hz₀_eq)
    have hdiff : (s₁ : Int) * (vVec 1).1 = (h₁' : Int) - (h₀' : Int) := by
      have hf1 : z₁.1 = (h₁' : Int) := congrArg Prod.fst hz₁_eq.symm
      have hf0 : z₀.1 = (h₀' : Int) := congrArg Prod.fst hz₀_eq.symm
      dsimp only [z₁] at hf1; omega
    have hprod_pos : 1 ≤ s₁ * (vVec 1).1.natAbs := by
      have : s₁ * (vVec 1).1.natAbs = ((h₁' : Int) - (h₀' : Int)).natAbs := by
        rw [← hdiff, Int.natAbs_mul, Int.natAbs_natCast]
      omega
    have hprod_lt : s₁ * (vVec 1).1.natAbs < P := by
      have h0lt := hH_lt h₀' hh₀'; have h1lt := hH_lt h₁' hh₁'
      have : s₁ * (vVec 1).1.natAbs = ((h₁' : Int) - (h₀' : Int)).natAbs := by
        rw [← hdiff, Int.natAbs_mul, Int.natAbs_natCast]
      omega
    have hv_pos : 1 ≤ (vVec 1).1.natAbs := by
      by_cases h0 : (vVec 1).1.natAbs = 0
      · rw [h0, Nat.mul_zero] at hprod_pos; omega
      · omega
    have hv_lt : (vVec 1).1.natAbs < P := by
      have hle : 1 * (vVec 1).1.natAbs ≤ s₁ * (vVec 1).1.natAbs := Nat.mul_le_mul_right _ hs₁_pos
      omega
    exact ⟨hv_pos, hv_lt⟩
  -- Assemble the final output `(h₀, u₀, w₁, w₂, S_lin)`!
  rcases FSet.mem_image.mp (hΓ₀_sub z₀ (hΓ₁_sub z₀ hz₀_Γ₁)) with ⟨h₀, hh₀_H, hz₀_eq⟩
  let u₀ := φ h₀
  let w₁ : Nat := (((vVec 1).1 % (P : Int) + (P : Int)) % (P : Int)).toNat
  let w₂ : Nat := (((vVec 1).2 % (P : Int) + (P : Int)) % (P : Int)).toNat
  let S_lin : List Nat := T.map (fun t => t - t₀)
  have hw₁_eq : (w₁ : Int) = ((vVec 1).1 % (P : Int) + (P : Int)) % (P : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hw₂_eq : (w₂ : Int) = ((vVec 1).2 % (P : Int) + (P : Int)) % (P : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hw₁_lt : w₁ < P := by
    have := Int.emod_lt_of_pos ((vVec 1).1 % (P : Int) + (P : Int)) (by omega : (0 : Int) < (P : Int)); omega
  have hw₂_lt : w₂ < P := by
    have := Int.emod_lt_of_pos ((vVec 1).2 % (P : Int) + (P : Int)) (by omega : (0 : Int) < (P : Int)); omega
  have hw₁_pos : 1 ≤ w₁ := by
    by_cases h0 : w₁ = 0
    · rw [h0] at hw₁_eq
      have hmod0 : (vVec 1).1 % (P : Int) = 0 := by
        have h1 : ((vVec 1).1 % (P : Int) + (P : Int)) % (P : Int) = (vVec 1).1 % (P : Int) := by
          rw [Int.add_emod_right, Int.emod_emod]
        omega
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod0
      have hka : (vVec 1).1.natAbs = P * k.natAbs := by
        rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
      by_cases hk0 : k.natAbs = 0
      · rw [hk0, Nat.mul_zero] at hka; omega
      · have : P * 1 ≤ P * k.natAbs := Nat.mul_le_mul_left P (by omega); omega
    · omega
  have hS_nd : S_lin.Nodup := by
    dsimp only [S_lin]
    have haux : ∀ l : List Nat, l.Nodup → (∀ t ∈ l, t₀ ≤ t) → (l.map (fun t => t - t₀)).Nodup := by
      intro l hnd hge; induction l with
      | nil => simp
      | cons a as ih =>
        have hc := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hc.2 (fun t ht => hge t (by simp [ht]))⟩
        rw [List.mem_map] at hm; obtain ⟨b, hb, hba⟩ := hm
        have ha := hge a (by simp); have hb' := hge b (by simp [hb])
        have : a = b := by omega
        subst this; exact hc.1 hb
    exact haux T hT_nd ht₀_min
  have hS_len : S_lin.length = T.length := List.length_map ..
  refine ⟨h₀, u₀, w₁, w₂, S_lin, hH_lt h₀ hh₀_H, hφ_lt h₀ hh₀_H, hw₁_pos, hw₁_lt, hw₂_lt, hS_nd, ?_, ?_, ?_⟩
  · intro s hs; rw [List.mem_map] at hs; obtain ⟨t, ht, rfl⟩ := hs
    have := List.mem_range.mp (List.mem_filter.mp ht).1; omega
  · rw [hS_len]; exact hT_dens
  · intro s hs; rw [List.mem_map] at hs; obtain ⟨t, ht, rfl⟩ := hs
    have hmem_Γ₁ := hshift_in_Γ₁ t ht
    rcases FSet.mem_image.mp (hΓ₀_sub _ (hΓ₁_sub _ hmem_Γ₁)) with ⟨h_s, hh_s_H, hpair_s⟩
    have hh_s_lt := hH_lt h_s hh_s_H
    have hφ_s_lt := hφ_lt h_s hh_s_H
    have hf_eq : (h_s : Int) = (h₀ : Int) + ((t - t₀ : Nat) : Int) * (vVec 1).1 := by
      have h1 : ((h_s : Int)) = z₀.1 + ((t - t₀ : Nat) : Int) * (vVec 1).1 := congrArg Prod.fst hpair_s
      have h2 : z₀.1 = (h₀ : Int) := congrArg Prod.fst hz₀_eq.symm
      omega
    have hsnd_eq : (φ h_s : Int) = (u₀ : Int) + ((t - t₀ : Nat) : Int) * (vVec 1).2 := by
      have h1 : ((φ h_s : Int)) = z₀.2 + ((t - t₀ : Nat) : Int) * (vVec 1).2 := congrArg Prod.snd hpair_s
      have h2 : z₀.2 = (u₀ : Int) := congrArg Prod.snd hz₀_eq.symm
      omega
    have hw₁_mod : (w₁ : Int) % (P : Int) = (vVec 1).1 % (P : Int) := by
      rw [hw₁_eq, Int.add_emod_right, Int.emod_emod, Int.emod_emod]
    have hw₂_mod : (w₂ : Int) % (P : Int) = (vVec 1).2 % (P : Int) := by
      rw [hw₂_eq, Int.add_emod_right, Int.emod_emod, Int.emod_emod]
    have hh_mod : (h₀ + (t - t₀) * w₁) % P = h_s := by
      have hint : (((h₀ + (t - t₀) * w₁) % P : Nat) : Int) = (h_s : Int) := by
        rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.add_emod, Int.mul_emod, hw₁_mod,
            ← Int.mul_emod, ← Int.add_emod, ← hf_eq, Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hh_s_lt)]
      exact Int.ofNat.inj hint
    have hφ_mod : (u₀ + (t - t₀) * w₂) % P = φ h_s := by
      have hint : (((u₀ + (t - t₀) * w₂) % P : Nat) : Int) = (φ h_s : Int) := by
        rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.add_emod, Int.mul_emod, hw₂_mod,
            ← Int.mul_emod, ← Int.add_emod, ← hsnd_eq, Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hφ_s_lt)]
      exact Int.ofNat.inj hint
    rw [hh_mod, hφ_mod]
    exact ⟨hh_s_H, rfl⟩

end Wave8Crowns.BSGAndRuzsaModel
