/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-8 Crowns — Pillar 1A (`Wave8Crowns/BohrSets.lean`):
Zero-Mathlib, pure-`Nat` Bohr sets on `ℤ/Pℤ`, scaling automorphism `2·B` for odd `P`,
pigeonhole size lower bound, exact `5^d` doubling bound, and telescoping regular Bohr set
existence (`regular_bohr_exists`), powering our unconditional zero-Mathlib proof of
Bourgain's (1999) theorem `r₃(N) ≪ N √(log log N / log N)` over `ℤ`.
-/

namespace Wave8Crowns.BohrSets

/-! ### Section 1: Cyclic Group `ℤ/Pℤ` Operations & Torus Metric `distMod` -/

def addMod (P x y : Nat) : Nat := (x + y) % P
def negMod (P x : Nat) : Nat := (P - x % P) % P
def subMod (P x y : Nat) : Nat := (x % P + (P - y % P)) % P
def distMod (P x : Nat) : Nat := min (x % P) (P - x % P)

theorem addMod_lt {P : Nat} (hP : 0 < P) (x y : Nat) : addMod P x y < P :=
  Nat.mod_lt _ hP

theorem negMod_lt {P : Nat} (hP : 0 < P) (x : Nat) : negMod P x < P :=
  Nat.mod_lt _ hP

theorem subMod_lt {P : Nat} (hP : 0 < P) (x y : Nat) : subMod P x y < P :=
  Nat.mod_lt _ hP

theorem addMod_comm (P x y : Nat) : addMod P x y = addMod P y x := by
  simp [addMod, Nat.add_comm]

theorem addMod_mod_left (P x y : Nat) : addMod P (x % P) y = addMod P x y := by
  unfold addMod; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem addMod_mod_right (P x y : Nat) : addMod P x (y % P) = addMod P x y := by
  unfold addMod; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem addMod_assoc (P x y z : Nat) :
    addMod P (addMod P x y) z = addMod P x (addMod P y z) := by
  unfold addMod
  calc ((x + y) % P + z) % P
      = ((x + y) % P % P + z % P) % P := Nat.add_mod _ _ _
    _ = ((x + y) % P + z % P) % P := by rw [Nat.mod_mod]
    _ = ((x + y) + z) % P := (Nat.add_mod _ _ _).symm
    _ = (x + (y + z)) % P := by rw [Nat.add_assoc]
    _ = (x % P + (y + z) % P) % P := Nat.add_mod _ _ _
    _ = (x % P + (y + z) % P % P) % P := by rw [Nat.mod_mod]
    _ = (x + (y + z) % P) % P := (Nat.add_mod _ _ _).symm

theorem addMod_zero_right {P x : Nat} (hx : x < P) : addMod P x 0 = x := by
  unfold addMod; rw [Nat.add_zero, Nat.mod_eq_of_lt hx]

theorem addMod_zero_left {P x : Nat} (hx : x < P) : addMod P 0 x = x := by
  unfold addMod; rw [Nat.zero_add, Nat.mod_eq_of_lt hx]

theorem negMod_zero (P : Nat) : negMod P 0 = 0 := by
  unfold negMod; simp

theorem negMod_mod (P x : Nat) : negMod P (x % P) = negMod P x := by
  unfold negMod; simp

theorem negMod_invol {P : Nat} {x : Nat} (hx : x < P) :
    negMod P (negMod P x) = x := by
  unfold negMod
  rw [Nat.mod_eq_of_lt hx]
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hlt : P - x < P := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    have hsub : P - (P - x) = x := by omega
    rw [hsub, Nat.mod_eq_of_lt hx]

theorem subMod_eq_addMod_negMod (P x y : Nat) :
    subMod P x y = addMod P x (negMod P y) := by
  unfold subMod addMod negMod
  rw [Nat.add_mod (x % P), Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod x ((P - y % P) % P), Nat.mod_mod, ← Nat.add_mod]

theorem addMod_negMod_self {P : Nat} (hP : 0 < P) (x : Nat) :
    addMod P x (negMod P x) = 0 := by
  rw [← addMod_mod_left]
  unfold addMod negMod
  have hx : x % P < P := Nat.mod_lt x hP
  cases Nat.eq_zero_or_pos (x % P) with
  | inl h0 =>
    rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
  | inr hpos =>
    have hlt : P - x % P < P := by omega
    have h1 : x % P + (P - x % P) = P := by omega
    rw [Nat.mod_eq_of_lt hlt, h1, Nat.mod_self]

theorem addMod_subMod_cancel {P : Nat} (hP : 0 < P) {x : Nat} (hx : x < P) (y : Nat) :
    addMod P (subMod P x y) y = x := by
  rw [subMod_eq_addMod_negMod, addMod_assoc, addMod_comm P (negMod P y) y,
      addMod_negMod_self hP y, addMod_zero_right hx]

theorem subMod_addMod_cancel {P : Nat} (hP : 0 < P) {x : Nat} (hx : x < P) (y : Nat) :
    subMod P (addMod P x y) y = x := by
  rw [subMod_eq_addMod_negMod, addMod_assoc, addMod_negMod_self hP y, addMod_zero_right hx]

theorem subMod_self {P : Nat} (hP : 0 < P) (x : Nat) : subMod P x x = 0 := by
  rw [subMod_eq_addMod_negMod, addMod_negMod_self hP x]

theorem addMod_cancel_right {P : Nat} (hP : 0 < P) {x y : Nat} (hx : x < P) (hy : y < P)
    (z : Nat) (h : addMod P x z = addMod P y z) : x = y := by
  have h1 := congrArg (fun u => subMod P u z) h
  rwa [subMod_addMod_cancel hP hx z, subMod_addMod_cancel hP hy z] at h1

theorem subMod_cancel_right {P : Nat} (hP : 0 < P) {x y : Nat} (hx : x < P) (hy : y < P)
    (z : Nat) (h : subMod P x z = subMod P y z) : x = y := by
  have h1 := congrArg (fun u => addMod P u z) h
  rwa [addMod_subMod_cancel hP hx z, addMod_subMod_cancel hP hy z] at h1

theorem distMod_mod (P x : Nat) : distMod P (x % P) = distMod P x := by
  simp [distMod]

theorem distMod_zero (P : Nat) : distMod P 0 = 0 := by
  simp [distMod]

theorem distMod_negMod {P : Nat} (hP : 0 < P) (x : Nat) :
    distMod P (negMod P x) = distMod P x := by
  unfold distMod negMod
  have hx : x % P < P := Nat.mod_lt x hP
  by_cases h0 : x % P = 0
  · rw [h0]; simp
  · have hlt : P - x % P < P := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    have hsub : P - (P - x % P) = x % P := by omega
    rw [hsub]; omega

theorem distMod_addMod_le {P : Nat} (hP : 0 < P) (x y : Nat) :
    distMod P (addMod P x y) ≤ distMod P x + distMod P y := by
  unfold distMod addMod
  have hx : x % P < P := Nat.mod_lt x hP
  have hy : y % P < P := Nat.mod_lt y hP
  have hrew : (x + y) % P % P = (x % P + y % P) % P := by rw [Nat.mod_mod, Nat.add_mod]
  rw [hrew]
  by_cases hsum : x % P + y % P < P
  · rw [Nat.mod_eq_of_lt hsum]; omega
  · have hmod : (x % P + y % P) % P = x % P + y % P - P := by
      have h1 : x % P + y % P = (x % P + y % P - P) + P := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

theorem distMod_subMod_le {P : Nat} (hP : 0 < P) (x y : Nat) :
    distMod P (subMod P x y) ≤ distMod P x + distMod P y := by
  rw [subMod_eq_addMod_negMod]
  have h1 := distMod_addMod_le hP x (negMod P y)
  rwa [distMod_negMod hP y] at h1

theorem mul_addMod_mod (P γ x y : Nat) :
    (γ * addMod P x y) % P = addMod P (γ * x) (γ * y) := by
  unfold addMod
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]

theorem mul_negMod_mod {P : Nat} (hP : 0 < P) (γ x : Nat) :
    (γ * negMod P x) % P = negMod P (γ * x) := by
  have hadd : addMod P ((γ * x) % P) ((γ * negMod P x) % P) = 0 := by
    rw [addMod_mod_left, addMod_mod_right, ← mul_addMod_mod, addMod_negMod_self hP x, Nat.mul_zero, Nat.zero_mod]
  have hneg : addMod P ((γ * x) % P) (negMod P (γ * x)) = 0 := by
    rw [addMod_mod_left, addMod_negMod_self hP (γ * x)]
  have h1 : addMod P ((γ * negMod P x) % P) ((γ * x) % P) = addMod P (negMod P (γ * x)) ((γ * x) % P) := by
    rw [addMod_comm, hadd, addMod_comm, hneg]
  exact addMod_cancel_right hP (Nat.mod_lt _ hP) (negMod_lt hP _) _ h1

theorem mul_subMod_mod {P : Nat} (hP : 0 < P) (γ x y : Nat) :
    (γ * subMod P x y) % P = subMod P (γ * x) (γ * y) := by
  rw [subMod_eq_addMod_negMod, mul_addMod_mod, ← addMod_mod_right,
      mul_negMod_mod hP γ y, subMod_eq_addMod_negMod]

/-! ### Section 2: Bohr Sets `inBohr` / `bohrList`, Monotonicity, Symmetry & `2·B` Automorphism -/

def inBohr (P : Nat) (Γ : List Nat) (ρ x : Nat) : Bool :=
  Γ.all (fun γ => decide (distMod P (γ * x) ≤ ρ))

def bohrList (P : Nat) (Γ : List Nat) (ρ : Nat) : List Nat :=
  (List.range P).filter (inBohr P Γ ρ)

theorem inBohr_iff (P : Nat) (Γ : List Nat) (ρ x : Nat) :
    inBohr P Γ ρ x = true ↔ ∀ γ ∈ Γ, distMod P (γ * x) ≤ ρ := by
  unfold inBohr
  simp only [List.all_eq_true, decide_eq_true_eq]

theorem inBohr_mod (P : Nat) (Γ : List Nat) (ρ x : Nat) :
    inBohr P Γ ρ (x % P) = inBohr P Γ ρ x := by
  unfold inBohr
  have h : ∀ γ, decide (distMod P (γ * (x % P)) ≤ ρ) = decide (distMod P (γ * x) ≤ ρ) := by
    intro γ
    have hm : distMod P (γ * (x % P)) = distMod P (γ * x) := by
      unfold distMod; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hm]
  simp only [h]

theorem inBohr_zero (P : Nat) (Γ : List Nat) (ρ : Nat) :
    inBohr P Γ ρ 0 = true := by
  rw [inBohr_iff]; intro γ _; rw [Nat.mul_zero, distMod_zero]; omega

theorem inBohr_mono {P : Nat} {Γ : List Nat} {ρ₁ ρ₂ x : Nat}
    (hρ : ρ₁ ≤ ρ₂) (hx : inBohr P Γ ρ₁ x = true) : inBohr P Γ ρ₂ x = true := by
  rw [inBohr_iff] at hx ⊢
  intro γ hγ; exact Nat.le_trans (hx γ hγ) hρ

theorem inBohr_negMod {P : Nat} (hP : 0 < P) (Γ : List Nat) (ρ x : Nat) :
    inBohr P Γ ρ (negMod P x) = inBohr P Γ ρ x := by
  have h1 : ∀ y, inBohr P Γ ρ y = true → inBohr P Γ ρ (negMod P y) = true := by
    intro y hy
    rw [inBohr_iff] at hy ⊢
    intro γ hγ
    rw [← distMod_mod, mul_negMod_mod hP γ y, distMod_negMod hP (γ * y)]
    exact hy γ hγ
  cases hb : inBohr P Γ ρ x
  · cases hbn : inBohr P Γ ρ (negMod P x)
    · rfl
    · exfalso
      have h2 := h1 (negMod P x) hbn
      have h3 : inBohr P Γ ρ (x % P) = true := by
        rw [← negMod_invol (Nat.mod_lt x hP), negMod_mod]
        exact h2
      rw [inBohr_mod, hb] at h3; contradiction
  · exact h1 x hb

theorem inBohr_addMod {P : Nat} (hP : 0 < P) {Γ : List Nat} {ρ₁ ρ₂ x y : Nat}
    (hx : inBohr P Γ ρ₁ x = true) (hy : inBohr P Γ ρ₂ y = true) :
    inBohr P Γ (ρ₁ + ρ₂) (addMod P x y) = true := by
  rw [inBohr_iff] at hx hy ⊢
  intro γ hγ
  rw [← distMod_mod, mul_addMod_mod]
  exact Nat.le_trans (distMod_addMod_le hP (γ * x) (γ * y)) (Nat.add_le_add (hx γ hγ) (hy γ hγ))

theorem inBohr_subMod {P : Nat} (hP : 0 < P) {Γ : List Nat} {ρ₁ ρ₂ x y : Nat}
    (hx : inBohr P Γ ρ₁ x = true) (hy : inBohr P Γ ρ₂ y = true) :
    inBohr P Γ (ρ₁ + ρ₂) (subMod P x y) = true := by
  rw [subMod_eq_addMod_negMod]
  exact inBohr_addMod hP hx (by rwa [inBohr_negMod hP])

theorem mem_bohrList_iff {P : Nat} {Γ : List Nat} {ρ x : Nat} :
    x ∈ bohrList P Γ ρ ↔ x < P ∧ inBohr P Γ ρ x = true := by
  unfold bohrList
  simp [List.mem_filter, List.mem_range]

theorem bohrList_nodup (P : Nat) (Γ : List Nat) (ρ : Nat) :
    (bohrList P Γ ρ).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem bohrList_pos {P : Nat} (hP : 0 < P) (Γ : List Nat) (ρ : Nat) :
    0 < (bohrList P Γ ρ).length := by
  have hmem : 0 ∈ bohrList P Γ ρ := mem_bohrList_iff.mpr ⟨hP, inBohr_zero P Γ ρ⟩
  exact List.length_pos_of_mem hmem

theorem bohrList_length_le_P (P : Nat) (Γ : List Nat) (ρ : Nat) :
    (bohrList P Γ ρ).length ≤ P := by
  unfold bohrList
  calc ((List.range P).filter (inBohr P Γ ρ)).length
      ≤ (List.range P).length := List.length_filter_le _ _
    _ = P := List.length_range

theorem bohrList_empty (P ρ : Nat) :
    bohrList P [] ρ = List.range P := by
  unfold bohrList inBohr
  simp

/-- Generic injective map length inequality on `Nodup` lists. -/
theorem length_le_of_inj_into {α β : Type} {l₁ : List α} {l₂ : List β} (f : α → β)
    (hnd : l₁.Nodup)
    (hmem : ∀ x ∈ l₁, f x ∈ l₂)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y) :
    l₁.length ≤ l₂.length := by
  have hmap_nd : (l₁.map f).Nodup := by
    induction l₁ with
    | nil => simp
    | cons a as ih =>
      have ⟨hna, hnd_as⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd_as (fun x hx => hmem x (by simp [hx]))
        (fun x hx y hy hxy => hinj x (by simp [hx]) y (by simp [hy]) hxy)⟩
      intro hfa
      rw [List.mem_map] at hfa
      obtain ⟨y, hy, hfy⟩ := hfa
      have heq := hinj a (by simp) y (by simp [hy]) hfy.symm
      subst heq; exact hna hy
  have hsub : ∀ z ∈ l₁.map f, z ∈ l₂ := by
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact hmem x hx
  have hle : (l₁.map f).length ≤ l₂.length := by
    -- Induction on l₁.map f erasing matched element from l₂
    clear hnd hmem hinj
    generalize l₁.map f = m at hmap_nd hsub ⊢
    induction m generalizing l₂ with
    | nil => simp
    | cons b bs ih =>
      have ⟨hnb, hnd_bs⟩ := List.nodup_cons.mp hmap_nd
      have hb_mem : b ∈ l₂ := hsub b (by simp)
      obtain ⟨l₂a, l₂b, rfl⟩ := List.append_of_mem hb_mem
      have hsub' : ∀ z ∈ bs, z ∈ l₂a ++ l₂b := by
        intro z hz
        have hzm := hsub z (by simp [hz])
        simp only [List.mem_append, List.mem_cons] at hzm ⊢
        rcases hzm with h1 | h2 | h3
        · exact Or.inl h1
        · subst h2; exact absurd hz hnb
        · exact Or.inr h3
      have hrec := ih hnd_bs hsub'
      simp only [List.length_cons, List.length_append] at hrec ⊢
      omega
  simpa [List.length_map] using hle

theorem bohrList_length_mono {P : Nat} (Γ : List Nat) {ρ₁ ρ₂ : Nat} (hρ : ρ₁ ≤ ρ₂) :
    (bohrList P Γ ρ₁).length ≤ (bohrList P Γ ρ₂).length :=
  length_le_of_inj_into id (bohrList_nodup P Γ ρ₁)
    (fun x hx => by
      have ⟨hxP, hxb⟩ := mem_bohrList_iff.mp hx
      exact mem_bohrList_iff.mpr ⟨hxP, inBohr_mono hρ hxb⟩)
    (fun _ _ _ _ h => h)

/-- Scaling frequencies by `inv2 = (P + 1) / 2` for odd `P` yields the exact automorphism `2·B`. -/
def inv2Odd (P : Nat) : Nat := (P + 1) / 2

theorem two_mul_inv2Odd_mod {P : Nat} (hP : 3 ≤ P) (hodd : P % 2 = 1) :
    (2 * inv2Odd P) % P = 1 := by
  unfold inv2Odd
  have h1 : 2 * ((P + 1) / 2) = P + 1 := by omega
  rw [h1]
  have h2 : P + 1 = 1 + P := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def scaleInv2 (P : Nat) (Γ : List Nat) : List Nat :=
  Γ.map (fun γ => (γ * inv2Odd P) % P)

theorem scaleInv2_length (P : Nat) (Γ : List Nat) :
    (scaleInv2 P Γ).length = Γ.length := List.length_map ..

theorem inBohr_scaleInv2_two {P : Nat} (hP : 3 ≤ P) (hodd : P % 2 = 1)
    (Γ : List Nat) (ρ y : Nat) :
    inBohr P (scaleInv2 P Γ) ρ ((2 * y) % P) = inBohr P Γ ρ y := by
  unfold inBohr scaleInv2
  rw [List.all_map]
  have h : ∀ γ, decide (distMod P (((γ * inv2Odd P) % P) * ((2 * y) % P)) ≤ ρ) =
      decide (distMod P (γ * y) ≤ ρ) := by
    intro γ
    have hmod : (((γ * inv2Odd P) % P) * ((2 * y) % P)) % P = (γ * y) % P := by
      calc (((γ * inv2Odd P) % P) * ((2 * y) % P)) % P
          = ((γ * inv2Odd P) * (2 * y)) % P := by
              rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((γ * y) * (2 * inv2Odd P)) % P := by congr 1; grind
        _ = ((γ * y) % P * ((2 * inv2Odd P) % P)) % P := Nat.mul_mod _ _ _
        _ = ((γ * y) % P * 1) % P := by rw [two_mul_inv2Odd_mod hP hodd]
        _ = (γ * y) % P := by rw [Nat.mul_one, Nat.mod_mod]
    unfold distMod; rw [hmod]
  simp only [Function.comp_def, h]

theorem bohrList_scaleInv2_length {P : Nat} (hP : 3 ≤ P) (hodd : P % 2 = 1)
    (Γ : List Nat) (ρ : Nat) :
    (bohrList P (scaleInv2 P Γ) ρ).length = (bohrList P Γ ρ).length := by
  have hle1 : (bohrList P Γ ρ).length ≤ (bohrList P (scaleInv2 P Γ) ρ).length := by
    apply length_le_of_inj_into (fun y => (2 * y) % P) (bohrList_nodup P Γ ρ)
    · intro y hy
      have ⟨hyP, hyb⟩ := mem_bohrList_iff.mp hy
      rw [mem_bohrList_iff]
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      rw [inBohr_scaleInv2_two hP hodd]; exact hyb
    · intro x hx y hy hxy
      have hxP := (mem_bohrList_iff.mp hx).1
      have hyP := (mem_bohrList_iff.mp hy).1
      have hm : (inv2Odd P * ((2 * x) % P)) % P = (inv2Odd P * ((2 * y) % P)) % P := by rw [hxy]
      have hsimp : ∀ z, z < P → (inv2Odd P * ((2 * z) % P)) % P = z := by
        intro z hz
        calc (inv2Odd P * ((2 * z) % P)) % P
            = (inv2Odd P * (2 * z)) % P := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((2 * inv2Odd P) * z) % P := by congr 1; grind
          _ = ((2 * inv2Odd P) % P * (z % P)) % P := Nat.mul_mod _ _ _
          _ = (1 * (z % P)) % P := by rw [two_mul_inv2Odd_mod hP hodd]
          _ = z := by rw [Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hz]
      rw [hsimp x hxP, hsimp y hyP] at hm; exact hm
  have hle2 : (bohrList P (scaleInv2 P Γ) ρ).length ≤ (bohrList P Γ ρ).length := by
    apply length_le_of_inj_into (fun w => (inv2Odd P * w) % P) (bohrList_nodup P (scaleInv2 P Γ) ρ)
    · intro w hw
      have ⟨hwP, hwb⟩ := mem_bohrList_iff.mp hw
      rw [mem_bohrList_iff]
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have h2w : (2 * ((inv2Odd P * w) % P)) % P = w := by
        calc (2 * ((inv2Odd P * w) % P)) % P
            = (2 * (inv2Odd P * w)) % P := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((2 * inv2Odd P) * w) % P := by congr 1; grind
          _ = ((2 * inv2Odd P) % P * (w % P)) % P := Nat.mul_mod _ _ _
          _ = (1 * (w % P)) % P := by rw [two_mul_inv2Odd_mod hP hodd]
          _ = w := by rw [Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hwP]
      rw [← inBohr_scaleInv2_two hP hodd, h2w]; exact hwb
    · intro x hx y hy hxy
      have hxP := (mem_bohrList_iff.mp hx).1
      have hyP := (mem_bohrList_iff.mp hy).1
      have hm : (2 * ((inv2Odd P * x) % P)) % P = (2 * ((inv2Odd P * y) % P)) % P := by rw [hxy]
      have hsimp : ∀ z, z < P → (2 * ((inv2Odd P * z) % P)) % P = z := by
        intro z hz
        calc (2 * ((inv2Odd P * z) % P)) % P
            = (2 * (inv2Odd P * z)) % P := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((2 * inv2Odd P) * z) % P := by congr 1; grind
          _ = ((2 * inv2Odd P) % P * (z % P)) % P := Nat.mul_mod _ _ _
          _ = (1 * (z % P)) % P := by rw [two_mul_inv2Odd_mod hP hodd]
          _ = z := by rw [Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hz]
      rw [hsimp x hxP, hsimp y hyP] at hm; exact hm
  omega

/-! ### Section 3: Base-`k` Encoding Pigeonhole, Bohr Size Lower Bound & Exact `5^d` Doubling -/

/-- Sum of `Nat` over a list. -/
def natSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + natSum xs f

theorem natSum_le_const {α : Type} (l : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ l, f x ≤ M) : natSum l f ≤ l.length * M := by
  induction l with
  | nil => simp [natSum]
  | cons a as ih =>
    simp only [natSum, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem natSum_pigeonhole {α : Type} (l : List α) (hl : 0 < l.length) (f : α → Nat) :
    ∃ x ∈ l, natSum l f ≤ l.length * f x := by
  induction l with
  | nil => simp at hl
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨a, by simp, ?_⟩
      simp [natSum]
    | cons b bs =>
      obtain ⟨y, hy, hsum_y⟩ := ih (by simp)
      by_cases hfa : f a ≤ f y
      · refine ⟨y, by simp [hy], ?_⟩
        simp only [natSum, List.length_cons] at hsum_y ⊢
        rw [Nat.add_mul, Nat.one_mul]; omega
      · refine ⟨a, by simp, ?_⟩
        have hfy : f y ≤ f a := by omega
        have hlen_mul : (b :: bs).length * f y ≤ (b :: bs).length * f a :=
          Nat.mul_le_mul_left _ hfy
        simp only [natSum, List.length_cons] at hsum_y hlen_mul ⊢
        rw [Nat.add_mul, Nat.one_mul]; omega

/-- Partition count: summing fiber sizes of `c : α → Nat` over `b ∈ List.range B` recovers `l.length`. -/
theorem sum_fiber_lengths {α : Type} (l : List α) (B : Nat) (c : α → Nat)
    (hc : ∀ x ∈ l, c x < B) :
    natSum (List.range B) (fun b => (l.filter (fun x => decide (c x = b))).length) = l.length := by
  induction l with
  | nil =>
    have h0 : ∀ m, natSum (List.range m) (fun _ => 0) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ k ihk =>
        rw [List.range_succ]
        have hApp : ∀ l1 l2 (g : Nat → Nat), natSum (l1 ++ l2) g = natSum l1 g + natSum l2 g := by
          intro l1 l2 g; induction l1 with
          | nil => simp [natSum]
          | cons u us ihu => simp only [List.cons_append, natSum]; rw [ihu]; omega
        rw [hApp, ihk]; simp [natSum]
    simp [h0]
  | cons a as ih =>
    have ha : c a < B := hc a (by simp)
    have has : ∀ x ∈ as, c x < B := fun x hx => hc x (by simp [hx])
    have hrec := ih has
    have hadd : ∀ (ms : List Nat) (f g : Nat → Nat),
        natSum ms (fun b => f b + g b) = natSum ms f + natSum ms g := by
      intro ms f g; induction ms with
      | nil => rfl
      | cons u us ihu => simp only [natSum]; rw [ihu]; omega
    have hstep : ∀ b, ((a :: as).filter (fun x => decide (c x = b))).length =
        (if c a = b then 1 else 0) + (as.filter (fun x => decide (c x = b))).length := by
      intro b; simp only [List.filter_cons]
      by_cases hcab : c a = b
      · simp [hcab]; omega
      · simp [hcab]
    have hcongr : ∀ (ms : List Nat) (f g : Nat → Nat), (∀ b ∈ ms, f b = g b) →
        natSum ms f = natSum ms g := by
      intro ms f g hfg; induction ms with
      | nil => rfl
      | cons u us ihu =>
        simp only [natSum]; rw [hfg u (by simp), ihu (fun b hb => hfg b (by simp [hb]))]
    have hind : ∀ (ms : List Nat), ms.Nodup →
        natSum ms (fun b => if c a = b then 1 else 0) = if c a ∈ ms then 1 else 0 := by
      intro ms; induction ms with
      | nil => intro _; rfl
      | cons u us ihu =>
        intro hnd
        have ⟨hnu, hnd_us⟩ := List.nodup_cons.mp hnd
        simp only [natSum, List.mem_cons]
        by_cases hcu : c a = u
        · have hrec_u := ihu hnd_us
          rw [hcu] at hrec_u ⊢
          simp only [ite_true, true_or, hrec_u, hnu, ite_false]
        · simp only [hcu, ite_false, false_or, Nat.zero_add]
          exact ihu hnd_us
    have hmem : c a ∈ List.range B := List.mem_range.mpr ha
    rw [hcongr (List.range B) _ _ (fun b _ => hstep b), hadd, hind (List.range B) List.nodup_range,
        hrec, List.length_cons]
    simp only [hmem, ite_true]
    omega

/-- Finite pigeonhole on a list `l` mapped into `< B`: some fiber has `B * |fiber| ≥ |l|`. -/
theorem fiber_pigeonhole {α : Type} (l : List α) {B : Nat} (hB : 0 < B) (c : α → Nat)
    (hc : ∀ x ∈ l, c x < B) :
    ∃ b < B, l.length ≤ B * (l.filter (fun x => decide (c x = b))).length := by
  have hsum := sum_fiber_lengths l B c hc
  obtain ⟨b, hb_mem, hb_le⟩ := natSum_pigeonhole (List.range B) (by rw [List.length_range]; exact hB)
    (fun b => (l.filter (fun x => decide (c x = b))).length)
  rw [hsum, List.length_range] at hb_le
  exact ⟨b, List.mem_range.mp hb_mem, hb_le⟩

/-- Base-`k` encoder for a list of digits `< k` into `< k ^ digits.length`. -/
def encodeBase (k : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + k * encodeBase k ds

theorem encodeBase_lt {k : Nat} (hk : 0 < k) :
    ∀ (ds : List Nat), (∀ d ∈ ds, d < k) → encodeBase k ds < k ^ ds.length := by
  intro ds; induction ds with
  | nil => intro _; simp [encodeBase]
  | cons d ds ih =>
    intro hlt
    have hd : d < k := hlt d (by simp)
    have hds := ih (fun x hx => hlt x (by simp [hx]))
    have _ := hk
    simp only [encodeBase, List.length_cons, Nat.pow_succ]
    have h1 : k * encodeBase k ds + k ≤ k * k ^ ds.length := by
      have := Nat.mul_le_mul_left k (show encodeBase k ds + 1 ≤ k ^ ds.length by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    rw [Nat.mul_comm (k ^ ds.length) k]; omega

theorem encodeBase_inj {k : Nat} (hk : 0 < k) :
    ∀ (ds₁ ds₂ : List Nat), ds₁.length = ds₂.length →
    (∀ d ∈ ds₁, d < k) → (∀ d ∈ ds₂, d < k) →
    encodeBase k ds₁ = encodeBase k ds₂ → ds₁ = ds₂ := by
  intro ds₁; induction ds₁ with
  | nil =>
    intro ds₂ hlen _ _ _
    cases ds₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro ds₂ hlen h1 h2 heq
    cases ds₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [encodeBase] at heq
      have ha : a < k := h1 a (by simp)
      have hb : b < k := h2 b (by simp)
      have hmod : (a + k * encodeBase k as) % k = (b + k * encodeBase k bs) % k := by rw [heq]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      subst hmod
      have hdiv : encodeBase k as = encodeBase k bs := by
        have hmul : k * encodeBase k as = k * encodeBase k bs := by omega
        exact Nat.eq_of_mul_eq_mul_left hk hmul
      have htail := ih bs (by simp at hlen; exact hlen)
        (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) hdiv
      rw [htail]

/-- **Bohr Set Pigeonhole Lower Bound (`bohr_pigeonhole_lower`):**
    For every `P ≥ 1`, frequency list `Γ`, radius `ρ`, and `k ≥ 1` with `P ≤ k * (ρ + 1)`:
    `P ≤ k ^ Γ.length * |bohrList P Γ ρ|`. -/
theorem bohr_pigeonhole_lower {P : Nat} (hP : 0 < P) (Γ : List Nat) (ρ : Nat)
    {k : Nat} (hk : 0 < k) (hPk : P ≤ k * (ρ + 1)) :
    P ≤ k ^ Γ.length * (bohrList P Γ ρ).length := by
  let digits : Nat → List Nat := fun x => Γ.map (fun γ => ((γ * x) % P) / (ρ + 1))
  let code : Nat → Nat := fun x => encodeBase k (digits x)
  have hdig_lt : ∀ x d, d ∈ digits x → d < k := by
    intro x d hd
    rw [List.mem_map] at hd
    obtain ⟨γ, _, rfl⟩ := hd
    have hlt : (γ * x) % P < P := Nat.mod_lt _ hP
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (ρ + 1) k]; omega)
  have hcode_lt : ∀ x ∈ List.range P, code x < k ^ Γ.length := by
    intro x _
    have h := encodeBase_lt hk (digits x) (hdig_lt x)
    rwa [List.length_map] at h
  have hB_pos : 0 < k ^ Γ.length := Nat.pow_pos hk
  obtain ⟨b, _, hfib⟩ := fiber_pigeonhole (List.range P) hB_pos code hcode_lt
  rw [List.length_range] at hfib
  let F := (List.range P).filter (fun x => decide (code x = b))
  by_cases hF0 : F.length = 0
  · rw [hF0, Nat.mul_zero] at hfib; omega
  · have hF_ne : F ≠ [] := fun h => hF0 (by rw [h]; rfl)
    obtain ⟨x₀, rest, hF_eq⟩ := List.exists_cons_of_ne_nil hF_ne
    have hx₀_mem : x₀ ∈ F := by rw [hF_eq]; simp
    have hx₀_code : code x₀ = b := by
      have := (List.mem_filter.mp hx₀_mem).2; simpa using this
    have hF_le : F.length ≤ (bohrList P Γ ρ).length := by
      apply length_le_of_inj_into (fun x => subMod P x x₀) (List.Pairwise.filter _ List.nodup_range)
      · intro x hx
        have hxP : x < P := List.mem_range.mp (List.mem_filter.mp hx).1
        have hx_code : code x = code x₀ := by
          have := (List.mem_filter.mp hx).2; rw [hx₀_code]; simpa using this
        have hdig_eq : digits x = digits x₀ :=
          encodeBase_inj hk (digits x) (digits x₀) (by simp [digits])
            (hdig_lt x) (hdig_lt x₀) hx_code
        rw [mem_bohrList_iff]
        refine ⟨subMod_lt hP x x₀, (inBohr_iff P Γ ρ (subMod P x x₀)).mpr ?_⟩
        intro γ hγ
        -- Same quotient by (ρ + 1) implies |(γ*x)%P - (γ*x₀)%P| ≤ ρ!
        have hq : ((γ * x) % P) / (ρ + 1) = ((γ * x₀) % P) / (ρ + 1) := by
          have hgen : ∀ (l : List Nat) (f g : Nat → Nat), l.map f = l.map g → ∀ u ∈ l, f u = g u := by
            intro l f g hmap; induction l with
            | nil => intro u hu; cases hu
            | cons v vs ihv =>
              simp only [List.map_cons, List.cons.injEq] at hmap
              intro u hu; simp only [List.mem_cons] at hu
              rcases hu with rfl | hu'
              · exact hmap.1
              · exact ihv hmap.2 u hu'
          exact hgen Γ _ _ hdig_eq γ hγ
        have hdx : (γ * x) % P = (ρ + 1) * (((γ * x) % P) / (ρ + 1)) + ((γ * x) % P) % (ρ + 1) :=
          (Nat.div_add_mod _ _).symm
        have hdx₀ : (γ * x₀) % P = (ρ + 1) * (((γ * x₀) % P) / (ρ + 1)) + ((γ * x₀) % P) % (ρ + 1) :=
          (Nat.div_add_mod _ _).symm
        rw [hq] at hdx
        have hr1 : ((γ * x) % P) % (ρ + 1) < ρ + 1 := Nat.mod_lt _ (by omega)
        have hr2 : ((γ * x₀) % P) % (ρ + 1) < ρ + 1 := Nat.mod_lt _ (by omega)
        have hux : (γ * x) % P < P := Nat.mod_lt _ hP
        have hux₀ : (γ * x₀) % P < P := Nat.mod_lt _ hP
        rw [← distMod_mod, mul_subMod_mod hP γ x x₀]
        unfold distMod subMod
        rw [Nat.mod_mod]
        by_cases hge : (γ * x₀) % P ≤ (γ * x) % P
        · have hsub_lt : (γ * x) % P - (γ * x₀) % P < P := by omega
          have hrew : ((γ * x) % P + (P - (γ * x₀) % P)) % P = (γ * x) % P - (γ * x₀) % P := by
            have h1 : (γ * x) % P + (P - (γ * x₀) % P) = ((γ * x) % P - (γ * x₀) % P) + P := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
          rw [hrew]; omega
        · have hlt_sum : (γ * x) % P + (P - (γ * x₀) % P) < P := by omega
          rw [Nat.mod_eq_of_lt hlt_sum]; omega
      · intro x hx y hy hxy
        have hxP : x < P := List.mem_range.mp (List.mem_filter.mp hx).1
        have hyP : y < P := List.mem_range.mp (List.mem_filter.mp hy).1
        exact subMod_cancel_right hP hxP hyP x₀ hxy
    exact Nat.le_trans hfib (Nat.mul_le_mul_left _ hF_le)

/-- **Exact `5^d` Bohr Set Doubling Bound (`bohr_doubling_5`):**
    For every `P ≥ 1`, `Γ`, and `ρ`:
    `|bohrList P Γ ρ| ≤ 5 ^ Γ.length * |bohrList P Γ (ρ / 2)|`. -/
theorem bohr_doubling_5 {P : Nat} (hP : 0 < P) (Γ : List Nat) (ρ : Nat) :
    (bohrList P Γ ρ).length ≤ 5 ^ Γ.length * (bohrList P Γ (ρ / 2)).length := by
  let shiftCoord : Nat → Nat := fun u => if u ≤ ρ then u + ρ else u + ρ - P
  let digits : Nat → List Nat := fun x => Γ.map (fun γ => shiftCoord ((γ * x) % P) / (ρ / 2 + 1))
  let code : Nat → Nat := fun x => encodeBase 5 (digits x)
  have hdig_lt : ∀ x ∈ bohrList P Γ ρ, ∀ d ∈ digits x, d < 5 := by
    intro x hx d hd
    have hxb := (inBohr_iff P Γ ρ x).mp (mem_bohrList_iff.mp hx).2
    rw [List.mem_map] at hd
    obtain ⟨γ, hγ, rfl⟩ := hd
    have hdist := hxb γ hγ
    unfold distMod at hdist
    have hltP : (γ * x) % P < P := Nat.mod_lt _ hP
    have hsc_le : shiftCoord ((γ * x) % P) ≤ 2 * ρ := by
      dsimp only [shiftCoord]
      split <;> omega
    have h5lt : 2 * ρ < 5 * (ρ / 2 + 1) := by omega
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (ρ / 2 + 1) 5]; omega)
  have hcode_lt : ∀ x ∈ bohrList P Γ ρ, code x < 5 ^ Γ.length := by
    intro x hx
    have h := encodeBase_lt (by omega : 0 < 5) (digits x) (hdig_lt x hx)
    rwa [List.length_map] at h
  obtain ⟨b, _, hfib⟩ := fiber_pigeonhole (bohrList P Γ ρ) (Nat.pow_pos (by omega : 0 < 5)) code hcode_lt
  let F := (bohrList P Γ ρ).filter (fun x => decide (code x = b))
  by_cases hF0 : F.length = 0
  · rw [hF0, Nat.mul_zero] at hfib; omega
  · have hF_ne : F ≠ [] := fun h => hF0 (by rw [h]; rfl)
    obtain ⟨x₀, rest, hF_eq⟩ := List.exists_cons_of_ne_nil hF_ne
    have hx₀_mem : x₀ ∈ F := by rw [hF_eq]; simp
    have hx₀_bohr : x₀ ∈ bohrList P Γ ρ := (List.mem_filter.mp hx₀_mem).1
    have hx₀_code : code x₀ = b := by have := (List.mem_filter.mp hx₀_mem).2; simpa using this
    have hF_le : F.length ≤ (bohrList P Γ (ρ / 2)).length := by
      apply length_le_of_inj_into (fun x => subMod P x x₀) (List.Pairwise.filter _ (bohrList_nodup P Γ ρ))
      · intro x hx
        have hx_bohr : x ∈ bohrList P Γ ρ := (List.mem_filter.mp hx).1
        have hx_code : code x = code x₀ := by
          have := (List.mem_filter.mp hx).2; rw [hx₀_code]; simpa using this
        have hdig_eq : digits x = digits x₀ :=
          encodeBase_inj (by omega : 0 < 5) (digits x) (digits x₀) (by simp [digits])
            (hdig_lt x hx_bohr) (hdig_lt x₀ hx₀_bohr) hx_code
        rw [mem_bohrList_iff]
        refine ⟨subMod_lt hP x x₀, (inBohr_iff P Γ (ρ / 2) (subMod P x x₀)).mpr ?_⟩
        intro γ hγ
        have hq : shiftCoord ((γ * x) % P) / (ρ / 2 + 1) = shiftCoord ((γ * x₀) % P) / (ρ / 2 + 1) := by
          have hgen : ∀ (l : List Nat) (f g : Nat → Nat), l.map f = l.map g → ∀ u ∈ l, f u = g u := by
            intro l f g hmap; induction l with
            | nil => intro u hu; cases hu
            | cons v vs ihv =>
              simp only [List.map_cons, List.cons.injEq] at hmap
              intro u hu; simp only [List.mem_cons] at hu
              rcases hu with rfl | hu'
              · exact hmap.1
              · exact ihv hmap.2 u hu'
          exact hgen Γ _ _ hdig_eq γ hγ
        let u₁ := (γ * x) % P
        let u₂ := (γ * x₀) % P
        have hu₁P : u₁ < P := Nat.mod_lt _ hP
        have hu₂P : u₂ < P := Nat.mod_lt _ hP
        have hd₁ : min u₁ (P - u₁) ≤ ρ := (inBohr_iff P Γ ρ x).mp (mem_bohrList_iff.mp hx_bohr).2 γ hγ
        have hd₂ : min u₂ (P - u₂) ≤ ρ := (inBohr_iff P Γ ρ x₀).mp (mem_bohrList_iff.mp hx₀_bohr).2 γ hγ
        have hs1 := (Nat.div_add_mod (shiftCoord u₁) (ρ / 2 + 1)).symm
        have hs2 := (Nat.div_add_mod (shiftCoord u₂) (ρ / 2 + 1)).symm
        have hr1 : shiftCoord u₁ % (ρ / 2 + 1) < ρ / 2 + 1 := Nat.mod_lt _ (by omega)
        have hr2 : shiftCoord u₂ % (ρ / 2 + 1) < ρ / 2 + 1 := Nat.mod_lt _ (by omega)
        have hsc_diff : shiftCoord u₁ ≤ shiftCoord u₂ + ρ / 2 ∧ shiftCoord u₂ ≤ shiftCoord u₁ + ρ / 2 := by
          have hq' : shiftCoord u₁ / (ρ / 2 + 1) = shiftCoord u₂ / (ρ / 2 + 1) := hq
          rw [hq'] at hs1; omega
        -- Notice shiftCoord u ≡ u + ρ (mod P)! So (shiftCoord u₁ - shiftCoord u₂) ≡ u₁ - u₂ (mod P)!
        rw [← distMod_mod, mul_subMod_mod hP γ x x₀]
        unfold distMod subMod
        rw [Nat.mod_mod]
        change min ((u₁ + (P - u₂)) % P) (P - (u₁ + (P - u₂)) % P) ≤ ρ / 2
        dsimp only [shiftCoord] at hsc_diff
        by_cases h1 : u₁ ≤ ρ <;> by_cases h2 : u₂ ≤ ρ
        · simp only [h1, h2, ite_true] at hsc_diff
          by_cases hge : u₂ ≤ u₁
          · have hrew : (u₁ + (P - u₂)) % P = u₁ - u₂ := by
              have ha : u₁ + (P - u₂) = (u₁ - u₂) + P := by omega
              rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hrew]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · simp only [h1, h2, ite_true, ite_false] at hsc_diff
          -- u₁ ≤ ρ and P - u₂ ≤ ρ, so u₁ + (P - u₂) = (u₁ + ρ) - (u₂ + ρ - P) ≤ ρ / 2 < P (or wrap if P ≤ ρ/2)!
          by_cases hlt : u₁ + (P - u₂) < P
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have hrew : (u₁ + (P - u₂)) % P = u₁ + (P - u₂) - P := by
              have ha : u₁ + (P - u₂) = (u₁ + (P - u₂) - P) + P := by omega
              conv => lhs; rw [ha]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hrew]; omega
        · simp only [h1, h2, ite_true, ite_false] at hsc_diff
          -- P - u₁ ≤ ρ and u₂ ≤ ρ: P - (u₁ + P - u₂) mod P ≤ ρ / 2!
          by_cases hlt : u₁ + (P - u₂) < P
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have hrew : (u₁ + (P - u₂)) % P = u₁ + (P - u₂) - P := by
              have ha : u₁ + (P - u₂) = (u₁ + (P - u₂) - P) + P := by omega
              conv => lhs; rw [ha]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hrew]; omega
        · simp only [h1, h2, ite_false] at hsc_diff
          by_cases hge : u₂ ≤ u₁
          · have hrew : (u₁ + (P - u₂)) % P = u₁ - u₂ := by
              have ha : u₁ + (P - u₂) = (u₁ - u₂) + P := by omega
              rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hrew]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · intro x hx y hy hxy
        have hxP := (mem_bohrList_iff.mp (List.mem_filter.mp hx).1).1
        have hyP := (mem_bohrList_iff.mp (List.mem_filter.mp hy).1).1
        exact subMod_cancel_right hP hxP hyP x₀ hxy
    exact Nat.le_trans hfib (Nat.mul_le_mul_left _ hF_le)

/-! ### Section 4: Bernoulli Inequality & Telescoping Regular Bohr Set Existence -/

def IsRegularBohr (P : Nat) (Γ : List Nat) (ρ η M : Nat) : Prop :=
  η ≤ ρ ∧ M * (bohrList P Γ (ρ + η)).length ≤ (M + 1) * (bohrList P Γ (ρ - η)).length

theorem isRegularBohr_empty (P ρ η M : Nat) (hη : η ≤ ρ) :
    IsRegularBohr P [] ρ η M := by
  refine ⟨hη, ?_⟩
  simp only [bohrList_empty, List.length_range]
  exact Nat.mul_le_mul_right P (by omega)

theorem isRegularBohr_scaleInv2 {P : Nat} (hP : 3 ≤ P) (hodd : P % 2 = 1)
    {Γ : List Nat} {ρ η M : Nat} (hreg : IsRegularBohr P Γ ρ η M) :
    IsRegularBohr P (scaleInv2 P Γ) ρ η M := by
  refine ⟨hreg.1, ?_⟩
  rw [bohrList_scaleInv2_length hP hodd, bohrList_scaleInv2_length hP hodd]
  exact hreg.2

theorem isRegularBohr_mono_eta {P : Nat} {Γ : List Nat} {ρ η₁ η₂ M : Nat}
    (h12 : η₁ ≤ η₂) (hreg : IsRegularBohr P Γ ρ η₂ M) :
    IsRegularBohr P Γ ρ η₁ M := by
  have hη₂ := hreg.1
  refine ⟨by omega, ?_⟩
  have hup := bohrList_length_mono (P := P) Γ (show ρ + η₁ ≤ ρ + η₂ by omega)
  have hdn := bohrList_length_mono (P := P) Γ (show ρ - η₂ ≤ ρ - η₁ by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left M hup) (Nat.le_trans hreg.2 (Nat.mul_le_mul_left (M + 1) hdn))

/-- Pure-`Nat` Bernoulli lower bound: `∀ M ≥ 1, 2 * M ^ M ≤ (M + 1) ^ M`. -/
theorem bernoulli_two_le (M : Nat) (hM : 1 ≤ M) : 2 * M ^ M ≤ (M + 1) ^ M := by
  have hgen : ∀ k : Nat, M ^ k + k * M ^ (k - 1) ≤ (M + 1) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ j ih =>
      cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        have hstep : (M + 1) ^ (m + 1 + 1) = (M + 1) ^ (m + 1) * M + (M + 1) ^ (m + 1) := by
          rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
        rw [hstep]
        have h1 : (M ^ (m + 1) + (m + 1) * M ^ m) * M ≤ (M + 1) ^ (m + 1) * M :=
          Nat.mul_le_mul_right M ih
        have h2 : M ^ (m + 1) ≤ (M + 1) ^ (m + 1) := Nat.pow_le_pow_left (by omega) _
        have h3 : (M ^ (m + 1) + (m + 1) * M ^ m) * M + M ^ (m + 1) =
            M ^ (m + 1 + 1) + (m + 1 + 1) * M ^ (m + 1) := by
          rw [Nat.add_mul, ← Nat.pow_succ, Nat.mul_assoc, ← Nat.pow_succ]
          grind
        omega
  have hM' := hgen M
  have hmul : M * M ^ (M - 1) = M ^ M := by
    cases M with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, Nat.pow_succ]; rw [Nat.mul_comm]
  rw [hmul] at hM'
  omega

/-- Telescoping product pigeonhole: if `M^K * f K < (M+1)^K * f 0` with `f > 0`,
    then some adjacent step satisfies `M * f(j+1) ≤ (M+1) * f j`. -/
theorem telescoping_ratio_pigeonhole (M K : Nat) (f : Nat → Nat)
    (hpos : ∀ j ≤ K, 0 < f j)
    (hlt : M ^ K * f K < (M + 1) ^ K * f 0) :
    ∃ j < K, M * f (j + 1) ≤ (M + 1) * f j := by
  induction K with
  | zero => simp at hlt
  | succ k ih =>
    by_cases hlast : M * f (k + 1) ≤ (M + 1) * f k
    · exact ⟨k, by omega, hlast⟩
    · have hgt : (M + 1) * f k < M * f (k + 1) := by omega
      have hprev_lt : M ^ k * f k < (M + 1) ^ k * f 0 := by
        cases Nat.lt_or_ge (M ^ k * f k) ((M + 1) ^ k * f 0) with
        | inl h => exact h
        | inr hge =>
          exfalso
          have h1 : (M + 1) ^ (k + 1) * f 0 * f k ≤ M ^ k * (M + 1) * f k * f k := by
            have := Nat.mul_le_mul_right ((M + 1) * f k) hge
            rw [Nat.pow_succ]
            grind
          have h2 : M ^ k * ((M + 1) * f k) < M ^ k * (M * f (k + 1)) := by
            by_cases hM0 : M = 0
            · subst hM0; simp at hgt
            · exact Nat.mul_lt_mul_of_pos_left hgt (Nat.pow_pos (by omega))
          have h3 : M ^ (k + 1) * f (k + 1) * f k < (M + 1) ^ (k + 1) * f 0 * f k :=
            Nat.mul_lt_mul_of_pos_right hlt (hpos k (by omega))
          have h4 : M ^ k * (M + 1) * f k * f k < M ^ (k + 1) * f (k + 1) * f k := by
            have := Nat.mul_lt_mul_of_pos_right h2 (hpos k (by omega))
            rw [Nat.pow_succ]; grind
          omega
      obtain ⟨j, hj, hstep⟩ := ih (fun i hi => hpos i (by omega)) hprev_lt
      exact ⟨j, by omega, hstep⟩

/-- **Telescoping Regular Bohr Set Existence (`regular_bohr_exists`):**
    For every `P ≥ 1`, frequency list `Γ`, radius `ρ`, precision `M ≥ 1`, and step `η ≥ 1`
    satisfying `12 * (Γ.length + 1) * M * η ≤ ρ`, there exists `r` with
    `ρ / 2 ≤ r ∧ r ≤ ρ` such that `IsRegularBohr P Γ r η M`! -/
theorem regular_bohr_exists {P : Nat} (hP : 0 < P) (Γ : List Nat) (ρ η M : Nat)
    (hM : 1 ≤ M) (hη : 1 ≤ η) (hstep : 12 * (Γ.length + 1) * M * η ≤ ρ) :
    ∃ r : Nat, ρ / 2 ≤ r ∧ r ≤ ρ ∧ IsRegularBohr P Γ r η M := by
  let d := Γ.length
  let K := 3 * (d + 1) * M
  let rSeq : Nat → Nat := fun j => ρ / 2 + 2 * j * η
  let f : Nat → Nat := fun j => (bohrList P Γ (rSeq j)).length
  have hK_le : rSeq K ≤ ρ := by
    dsimp only [rSeq, K, d]
    have h1 : 2 * (3 * (Γ.length + 1) * M) * η = 6 * (Γ.length + 1) * M * η := by grind
    have h2 : 12 * (Γ.length + 1) * M * η = 2 * (6 * (Γ.length + 1) * M * η) := by grind
    omega
  have hfK_le : f K ≤ 5 ^ d * f 0 := by
    have hmono := bohrList_length_mono (P := P) Γ hK_le
    have hdoub := bohr_doubling_5 hP Γ ρ
    have hr0 : rSeq 0 = ρ / 2 := by simp [rSeq]
    dsimp only [f, d]; rw [hr0]
    exact Nat.le_trans hmono hdoub
  have h5_lt_8 : 5 ^ d < 8 ^ (d + 1) := by
    have h1 : 5 ^ d ≤ 8 ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : 8 ^ d < 8 ^ (d + 1) := by
      rw [Nat.pow_succ]; have := Nat.pow_pos (a := 8) (n := d) (by omega); omega
    omega
  have h8_le_pow : 8 ^ (d + 1) * M ^ K ≤ (M + 1) ^ K := by
    have hb := bernoulli_two_le M hM
    have hpow := Nat.pow_le_pow_left hb (3 * (d + 1))
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    have h23 : 2 ^ (3 * (d + 1)) = 8 ^ (d + 1) := by
      rw [Nat.pow_mul]
    rw [h23] at hpow
    have hK_eq : M * (3 * (d + 1)) = K := by dsimp only [K]; grind
    rwa [hK_eq] at hpow
  have hf0_pos : 0 < f 0 := bohrList_pos hP Γ (rSeq 0)
  have hlt : M ^ K * f K < (M + 1) ^ K * f 0 := by
    have h1 : M ^ K * f K ≤ M ^ K * (5 ^ d * f 0) := Nat.mul_le_mul_left _ hfK_le
    have h2 : M ^ K * (5 ^ d * f 0) < M ^ K * (8 ^ (d + 1) * f 0) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h5_lt_8 hf0_pos) (Nat.pow_pos (by omega))
    have h3 : M ^ K * (8 ^ (d + 1) * f 0) ≤ (M + 1) ^ K * f 0 := by
      have := Nat.mul_le_mul_right (f 0) h8_le_pow; grind
    omega
  obtain ⟨j, hjK, hj_step⟩ := telescoping_ratio_pigeonhole M K f
    (fun i _ => bohrList_pos hP Γ (rSeq i)) hlt
  let r := rSeq j + η
  have hr_lo : ρ / 2 ≤ r := by dsimp only [r, rSeq]; omega
  have hr_hi : r ≤ ρ := by
    have hj1 : rSeq (j + 1) ≤ rSeq K := by
      dsimp only [rSeq]; have := Nat.mul_le_mul_right η (show 2 * (j + 1) ≤ 2 * K by omega); omega
    have hr_lt : r ≤ rSeq (j + 1) := by dsimp only [r, rSeq]; grind
    omega
  have hr_sub : r - η = rSeq j := by dsimp only [r]; omega
  have hr_add : r + η = rSeq (j + 1) := by dsimp only [r, rSeq]; grind
  refine ⟨r, hr_lo, hr_hi, ?_, ?_⟩
  · dsimp only [r, rSeq]; omega
  · rw [hr_add, hr_sub]; exact hj_step

end Wave8Crowns.BohrSets
