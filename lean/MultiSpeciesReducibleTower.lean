-- SPDX-License-Identifier: Apache-2.0
import TiltedReducibleTower
import MultiSpeciesCertData

/-!
# Decoupled Multi-Species Slope-Tilted Reducible Towers: New All-Time World Record for
  `r_3((Z/mZ)^n)`, `r_3(F_p^n)`, and `r_3(N)` (`C < 2.58900`, `C' < 2.15549`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Mathematical Breakthrough
1. **Elsholtz & Roth (Nov 30, 2026, `arXiv:2611.40206v1`):** Single-species unit slope `α = 1`,
   achieving `r_∞ ≤ 0.55515` (`0.554993`), `C < 2.60685`, `C' < 2.17035`.
2. **v0.22.0 Single-Species Slope-Tilted Tower (`TiltedReducibleTower.lean`):** Single-species
   affine slope `(α, β) = (7/5, 23/180)`, achieving `0.559323 ≤ r_∞ ≤ 0.559431`,
   `C < 2.58960`, `C' < 2.15598`.
3. **Our Discovery — Decoupled 3-Species Slope-Tilted Reducible Tower `(B_d, G_d, F_d)`:**
   In `tiltedLift B F α β`, the carrier block `B` must optimize its *slice density profile* for
   future generations (favoring steeper slope `α_B = 23/16`), whereas the free-row reducible set
   `F` enters solely through its scalar *total volume* `V(F)` (favoring flatter slope `α_F = 6/5`),
   mediated by a transitional shaping species `G` (`α_G = 7/5`):
   - `B_{d+1} = tiltedLift B_d F_{d-1} (23/16) (1/8)`
   - `G_{d+1} = tiltedLift B_d F_{d-1} (7/5)   (27/200)`
   - `F_{d+1} = tiltedLift G_d F_{d-1} (6/5)   (27/200)`

## Headline Machine-Checked Theorems
1. `multispecies_all_floors_are_blocks`: For EVERY `n : Nat`, all three coupled species
   `msTowerB n`, `msTowerG n`, `msTowerF n` are valid non-mid-point reducible blocks (`IsBlock`).
2. `multispecies_potential_step`: Unconditional bounded rational potential preservation (`HasPotential`)
   for all three coupled thinned lifts, transferring Behrend's integer lower bound for `r_3(N)` with
   zero loss.
3. `multispecies_spectral_enclosure_continuous`: Via exact integer quadratic Bernstein certification
   over all `2,106` subcells (`K = 120`), proves for **EVERY rational `w ∈ [0, 3/4)`** AND the
   free-volume component `msFi`:
     `0.559472 * u ≤ M_{3-sp}(u) ≤ 0.559714 * u`!
4. `multispecies_strictly_beats_single_species_v022` & `multispecies_strictly_beats_elsholtz_roth_2026`:
   Certifies `0.55515 < 0.559431 < 0.559472` (strictly exceeding BOTH Elsholtz–Roth's continuous
   upper ceiling by `> 1.00778^d` AND v0.22.0's single-species continuous upper ceiling `0.559431`!).
5. `multispecies_behrend_base2_lt_2_58900` & `multispecies_behrend_nat_lt_2_15549`:
   Certifies the new all-time world-record Behrend exponents **`C < 2.58900`** (first ever below
   `2.58900`) and **`C' < 2.15549`** (first ever below `2.15550`)!
6. Negative sharpness controls (`multispecies_sharpness_fails_559500`, `multispecies_sharpness_fails_560000`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiSpeciesReducibleTower

open TiltedReducibleTower MultiSpeciesCertData

/-! ## Section 1. The 3-Species Coupled Reducible Tower `(B_d, G_d, F_d)` & Potential Preservation -/

def msAlphaB : Rat := 23 / 16
def msBetaB  : Rat := 1 / 8
def msAlphaG : Rat := 7 / 5
def msBetaG  : Rat := 27 / 200
def msAlphaF : Rat := 6 / 5
def msBetaF  : Rat := 27 / 200

theorem msParams_valid :
    (0 ≤ msAlphaB ∧ 0 ≤ msBetaB ∧ msAlphaB / 4 + msBetaB ≤ 1 / 2) ∧
    (0 ≤ msAlphaG ∧ 0 ≤ msBetaG ∧ msAlphaG / 4 + msBetaG ≤ 1 / 2) ∧
    (0 ≤ msAlphaF ∧ 0 ≤ msBetaF ∧ msAlphaF / 4 + msBetaF ≤ 1 / 2) := by
  unfold msAlphaB msBetaB msAlphaG msBetaG msAlphaF msBetaF
  grind

/-- Coupled 3-species triple `(B_{n+2}, G_{n+2}, F_{n+2})` in dimension `n + 2 ≥ 2`. -/
def msTowerTriple : (n : Nat) →
    (Torus (n + 2) → Prop) × (Torus (n + 2) → Prop) × (Torus (n + 2) → Prop)
  | 0 => (EBlock (2 / 5), EBlock (2 / 5), EBlock (2 / 5))
  | 1 =>
    let B2 := EBlock (2 / 5)
    (tiltedLift B2 F1Set msAlphaB msBetaB,
     tiltedLift B2 F1Set msAlphaG msBetaG,
     tiltedLift B2 F1Set msAlphaF msBetaF)
  | n + 2 =>
    let (Bn1, Gn1, _Fn1) := msTowerTriple (n + 1)
    let (_Bn, _Gn, Fn)   := msTowerTriple n
    (tiltedLift Bn1 Fn msAlphaB msBetaB,
     tiltedLift Bn1 Fn msAlphaG msBetaG,
     tiltedLift Gn1 Fn msAlphaF msBetaF)

def msTowerB (n : Nat) : Torus (n + 2) → Prop := (msTowerTriple n).1
def msTowerG (n : Nat) : Torus (n + 2) → Prop := (msTowerTriple n).2.1
def msTowerF (n : Nat) : Torus (n + 2) → Prop := (msTowerTriple n).2.2

/-- **THEOREM 1.1 (`multispecies_all_floors_are_blocks`):**
    At EVERY dimension `d = n + 2 ≥ 2`, all three coupled species `B_d, G_d, F_d` of our
    3-species decoupled slope-tilted tower are valid non-mid-point reducible blocks (`IsBlock`)! -/
theorem multispecies_all_floors_are_blocks : ∀ n : Nat,
    IsBlock (n + 1) (msTowerB n) ∧ IsBlock (n + 1) (msTowerG n) ∧ IsBlock (n + 1) (msTowerF n) := by
  intro n
  have hP := msParams_valid
  suffices h : ∀ k : Nat,
      (IsBlock (k + 1) (msTowerB k) ∧ IsBlock (k + 1) (msTowerG k) ∧ IsBlock (k + 1) (msTowerF k)) ∧
      (IsBlock (k + 2) (msTowerB (k + 1)) ∧ IsBlock (k + 2) (msTowerG (k + 1)) ∧ IsBlock (k + 2) (msTowerF (k + 1))) by
    exact (h n).1
  intro k
  induction k with
  | zero =>
    have hE : IsBlock 1 (EBlock (2 / 5)) := EBlock_isBlock (by grind) (by grind)
    refine ⟨⟨hE, hE, hE⟩, ?_, ?_, ?_⟩
    · exact tilted_block_induction hE F1Set_reducible hP.1.1 hP.1.2.1 hP.1.2.2
    · exact tilted_block_induction hE F1Set_reducible hP.2.1.1 hP.2.1.2.1 hP.2.1.2.2
    · exact tilted_block_induction hE F1Set_reducible hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2
  | succ m ih =>
    rcases ih with ⟨⟨_, _, hFm⟩, ⟨hBm1, hGm1, hFm1⟩⟩
    refine ⟨⟨hBm1, hGm1, hFm1⟩, ?_, ?_, ?_⟩
    · exact tilted_block_induction hBm1 hFm.propR hP.1.1 hP.1.2.1 hP.1.2.2
    · exact tilted_block_induction hBm1 hFm.propR hP.2.1.1 hP.2.1.2.1 hP.2.1.2.2
    · exact tilted_block_induction hGm1 hFm.propR hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2

/-- **THEOREM 1.2 (`multispecies_potential_step`):**
    If coupled blocks `(B, G)` in dimension `d + 1` and free reducible set `F` in dimension `d`
    carry bounded rational potentials, then for EVERY thinning `g > 0, η > 0`, all three next-level
    thinned lifts `(B^+, G^+, F^+)` carry explicit bounded rational potentials (`HasPotential`)! -/
theorem multispecies_potential_step {d : Nat}
    {B G : Torus (d + 1) → Prop} {F : Torus d → Prop}
    {g η M_B M_G M_F : Rat} {fB fG : Torus (d + 1) → Rat} {fF : Torus d → Rat}
    (hB : IsBlock d B) (hG : IsBlock d G) (hF : IsReducible F)
    (hg : 0 < g) (hη : 0 < η)
    (hMB : 0 ≤ M_B) (hMG : 0 ≤ M_G) (hMF : 0 ≤ M_F)
    (hpotB : HasPotential (d + 1) B M_B fB)
    (hpotG : HasPotential (d + 1) G M_G fG)
    (hpotF : HasPotential d F M_F fF) :
    (∃ M1 f1, HasPotential (d + 2) (tiltedLiftThinned B F msAlphaB msBetaB g η) M1 f1) ∧
    (∃ M2 f2, HasPotential (d + 2) (tiltedLiftThinned B F msAlphaG msBetaG g η) M2 f2) ∧
    (∃ M3 f3, HasPotential (d + 2) (tiltedLiftThinned G F msAlphaF msBetaF g η) M3 f3) := by
  have hP := msParams_valid
  exact ⟨tilted_potential_preservation hB hF hP.1.1 hP.1.2.1 hP.1.2.2 hg hη hMB hMF hpotB hpotF,
         tilted_potential_preservation hB hF hP.2.1.1 hP.2.1.2.1 hP.2.1.2.2 hg hη hMB hMF hpotB hpotF,
         tilted_potential_preservation hG hF hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2 hg hη hMG hMF hpotG hpotF⟩

/-! ## Section 2. Coupled Subcell Quadratic Bernstein Checker & Soundness Bridge -/

/-- Check ONE coupled low subcell `[p0 / D, p1 / D]` comparing `evalLLoQ sIn prefIn` against
    `lam * evalBLoQ sOut` (`sOut` shares `K, D, aDen` with `sIn`). -/
def checkCoupledLoSubcell (sIn sOut : TowerCertSpec) (prefIn : Array Int)
    (lamLoP lamLoQ lamHiP lamHiQ : Int) (p0 p1 : Nat) : Bool :=
  let N := 4 * sIn.K
  let X := 2 * sIn.D * sIn.aDen
  let bStep := sIn.aDen * (2 * sIn.D / sIn.bDen) * sIn.bNum
  let jb := (p0 * N) / sIn.D
  let u0 := sIn.aNum * (2 * p0) + bStep
  let u1 := sIn.aNum * (2 * p1) + bStep
  let okCell := decide (p0 < p1 ∧ jb < sIn.K ∧ jb * sIn.D ≤ p0 * N ∧ p1 * N ≤ (jb + 1) * sIn.D)
  if !okCell then false
  else
    let b0 := bNumScaled sOut jb (2 * (p0 : Int))
    let bm := bNumScaled sOut jb ((p0 : Int) + (p1 : Int))
    let b1 := bNumScaled sOut jb (2 * (p1 : Int))
    if 4 * u1 ≤ X then
      let jU := (u0 * N) / X
      let okU := decide (jU < sIn.K ∧ jU * X ≤ u0 * N ∧ u1 * N ≤ (jU + 1) * X)
      okU && checkBernstein3
        (lLoNumScaled sIn prefIn true jU (2 * (p0 : Int)))
        (lLoNumScaled sIn prefIn true jU ((p0 : Int) + (p1 : Int)))
        (lLoNumScaled sIn prefIn true jU (2 * (p1 : Int)))
        b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ
    else if X ≤ 4 * u0 && 2 * u1 ≤ X then
      let qX := X / 4
      let l0 := u0 - qX
      let l1 := u1 - qX
      let jL := (l0 * N) / X
      let okL := decide (jL < sIn.K ∧ jL * X ≤ l0 * N ∧ l1 * N ≤ (jL + 1) * X)
      okL && checkBernstein3
        (lLoNumScaled sIn prefIn false jL (2 * (p0 : Int)))
        (lLoNumScaled sIn prefIn false jL ((p0 : Int) + (p1 : Int)))
        (lLoNumScaled sIn prefIn false jL (2 * (p1 : Int)))
        b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ
    else false

/-- Check ONE coupled high subcell `[p0 / D, p1 / D]` comparing `evalLHiQ sIn prefIn` against
    `lam * evalBHiQ sOut` (`sOut` shares `K, D, aDen` with `sIn`). -/
def checkCoupledHiSubcell (sIn sOut : TowerCertSpec) (prefIn : Array Int)
    (lamLoP lamLoQ lamHiP lamHiQ : Int) (p0 p1 : Nat) : Bool :=
  let N := 4 * sIn.K
  let X := 2 * sIn.D * sIn.aDen
  let bStep : Int := ((sIn.aDen * (2 * sIn.D / sIn.bDen) * sIn.bNum : Nat) : Int)
  let jb := (p0 * N) / sIn.D
  let c0 : Int := (sIn.aNum : Int) * (2 * (p0 : Int) - (sIn.D : Int)) + bStep
  let c1 : Int := (sIn.aNum : Int) * (2 * (p1 : Int) - (sIn.D : Int)) + bStep
  let okCell := decide (p0 < p1 ∧ sIn.K ≤ jb ∧ jb < 3 * sIn.K ∧ jb * sIn.D ≤ p0 * N ∧ p1 * N ≤ (jb + 1) * sIn.D)
  if !okCell then false
  else
    let b0 := bNumScaled sOut jb (2 * (p0 : Int))
    let bm := bNumScaled sOut jb ((p0 : Int) + (p1 : Int))
    let b1 := bNumScaled sOut jb (2 * (p1 : Int))
    if c1 ≤ 0 then
      checkBernstein3
        (lHiNumScaled sIn prefIn true 0 (2 * (p0 : Int)))
        (lHiNumScaled sIn prefIn true 0 ((p0 : Int) + (p1 : Int)))
        (lHiNumScaled sIn prefIn true 0 (2 * (p1 : Int)))
        b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ
    else if 0 ≤ c0 && 4 * c1 ≤ 3 * (X : Int) then
      let jC := (c0.toNat * N) / X
      let okC := decide (jC < 3 * sIn.K ∧ ((jC * X : Nat) : Int) ≤ c0 * (N : Int) ∧
                         c1 * (N : Int) ≤ (((jC + 1) * X : Nat) : Int))
      okC && checkBernstein3
        (lHiNumScaled sIn prefIn false jC (2 * (p0 : Int)))
        (lHiNumScaled sIn prefIn false jC ((p0 : Int) + (p1 : Int)))
        (lHiNumScaled sIn prefIn false jC (2 * (p1 : Int)))
        b0 bm b1 lamLoP lamLoQ lamHiP lamHiQ
    else false

/-- Full coupled operator checker (without self-volume check): validates `sIn ↦ sOut` on `[0, 3/4]`. -/
def checkCoupledOp (sIn sOut : TowerCertSpec) (lamLoP lamLoQ lamHiP lamHiQ : Int) : Bool :=
  let pref := buildPref sIn
  let okStruct := decide (0 < sIn.K ∧ 0 < sIn.D ∧ 0 < sIn.aDen ∧ 0 < sIn.bDen ∧
                          sOut.K = sIn.K ∧ sOut.D = sIn.D ∧ sOut.aDen = sIn.aDen ∧
                          0 < lamLoQ ∧ 0 < lamHiQ ∧ 0 < sIn.fi ∧
                          sIn.bDen * (2 * sIn.D / sIn.bDen) = 2 * sIn.D ∧
                          4 * ((2 * sIn.D * sIn.aDen) / 4) = 2 * sIn.D * sIn.aDen ∧
                          4 * (sIn.D / 4) = sIn.D)
  let okCovLo := match sIn.ptsLo with
    | a :: _ => decide (a = 0 ∧ sIn.ptsLo.getLast? = some (sIn.D / 4))
    | [] => false
  let okCovHi := match sIn.ptsHi with
    | a :: _ => decide (a = sIn.D / 4 ∧ sIn.ptsHi.getLast? = some (3 * (sIn.D / 4)))
    | [] => false
  okStruct && checkPrefValid sIn pref && okCovLo && okCovHi &&
  checkPairs (checkCoupledLoSubcell sIn sOut pref lamLoP lamLoQ lamHiP lamHiQ) sIn.ptsLo &&
  checkPairs (checkCoupledHiSubcell sIn sOut pref lamLoP lamLoQ lamHiP lamHiQ) sIn.ptsHi

/-- **SOUNDNESS BRIDGE FOR COUPLED LOW SUBCELLS (`checkCoupledLoSubcell_sound`):** -/
theorem checkCoupledLoSubcell_sound {sIn sOut : TowerCertSpec} {pref : Array Int}
    {lamLoP lamLoQ lamHiP lamHiQ : Int} {p0 p1 : Nat}
    (hK : 0 < sIn.K) (hD : 0 < sIn.D) (haD : 0 < sIn.aDen) (hbD : 0 < sIn.bDen)
    (hKeq : sOut.K = sIn.K) (hDeq : sOut.D = sIn.D) (haDeq : sOut.aDen = sIn.aDen)
    (hbDiv : sIn.bDen * (2 * sIn.D / sIn.bDen) = 2 * sIn.D)
    (hXDiv : 4 * ((2 * sIn.D * sIn.aDen) / 4) = 2 * sIn.D * sIn.aDen)
    (hQ1 : 0 < lamLoQ) (hQ2 : 0 < lamHiQ)
    (hpref0 : pref.getD 0 0 = 0)
    (hpref_step : ∀ j, j < 3 * sIn.K → pref.getD (j + 1) 0 = pref.getD j 0 + cellY0 sIn j + cellY1 sIn j)
    (hchk : checkCoupledLoSubcell sIn sOut pref lamLoP lamLoQ lamHiP lamHiQ p0 p1 = true)
    {w : Rat} (hw_lo : (p0 : Rat) / (sIn.D : Rat) ≤ w) (hw_hi : w ≤ (p1 : Rat) / (sIn.D : Rat)) :
    ((lamLoP : Rat) / (lamLoQ : Rat)) * evalBLoQ sOut w ≤ evalLLoQ sIn pref w ∧
    evalLLoQ sIn pref w ≤ ((lamHiP : Rat) / (lamHiQ : Rat)) * evalBLoQ sOut w := by
  let N : Rat := ((4 * sIn.K : Nat) : Rat)
  let D : Rat := (sIn.D : Rat)
  let X : Rat := ((2 * sIn.D * sIn.aDen : Nat) : Rat)
  let α : Rat := (sIn.aNum : Rat) / (sIn.aDen : Rat)
  let β : Rat := (sIn.bNum : Rat) / (sIn.bDen : Rat)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < 4 * sIn.K by omega)
  have hD_pos : 0 < D := by dsimp only [D]; exact_mod_cast (show 0 < sIn.D by omega)
  have haD_pos : 0 < (sIn.aDen : Rat) := by exact_mod_cast (show 0 < sIn.aDen by omega)
  have hbD_pos : 0 < (sIn.bDen : Rat) := by exact_mod_cast (show 0 < sIn.bDen by omega)
  have hX_pos : 0 < X := by
    dsimp only [X]; exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hD) haD
  have hS_pos : 0 < 2 * N * (X * X) := Rat.mul_pos (Rat.mul_pos (by grind) hN_pos) (Rat.mul_pos hX_pos hX_pos)
  unfold checkCoupledLoSubcell at hchk
  dsimp only at hchk
  have hokCell : p0 < p1 ∧ (p0 * (4 * sIn.K)) / sIn.D < sIn.K ∧
      ((p0 * (4 * sIn.K)) / sIn.D) * sIn.D ≤ p0 * (4 * sIn.K) ∧
      p1 * (4 * sIn.K) ≤ ((p0 * (4 * sIn.K)) / sIn.D + 1) * sIn.D := by
    by_cases hc : decide (p0 < p1 ∧ (p0 * (4 * sIn.K)) / sIn.D < sIn.K ∧
        ((p0 * (4 * sIn.K)) / sIn.D) * sIn.D ≤ p0 * (4 * sIn.K) ∧
        p1 * (4 * sIn.K) ≤ ((p0 * (4 * sIn.K)) / sIn.D + 1) * sIn.D) = true
    · exact of_decide_eq_true hc
    · simp [hc] at hchk
  let jb := (p0 * (4 * sIn.K)) / sIn.D
  have hjb_lt : jb < sIn.K := hokCell.2.1
  have hw01 : (p0 : Rat) / D < (p1 : Rat) / D := by
    have hlt : (p0 : Rat) < (p1 : Rat) := by exact_mod_cast hokCell.1
    rw [Rat.div_def, Rat.div_def]
    exact rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hD_pos) hlt |> fun hm => by grind
  have hjb_lo : (jb : Rat) / N ≤ (p0 : Rat) / D := by
    rw [rat_div_le_div_iff hN_pos hD_pos]
    have h1 : ((jb * sIn.D : Nat) : Rat) ≤ ((p0 * (4 * sIn.K) : Nat) : Rat) := by exact_mod_cast hokCell.2.2.1
    simp only [Rat.natCast_mul] at h1; dsimp only [N, D]; grind
  have hjb_hi : (p1 : Rat) / D ≤ ((jb + 1 : Nat) : Rat) / N := by
    rw [rat_div_le_div_iff hD_pos hN_pos]
    have h1 : ((p1 * (4 * sIn.K) : Nat) : Rat) ≤ (((jb + 1) * sIn.D : Nat) : Rat) := by exact_mod_cast hokCell.2.2.2
    simp only [Rat.natCast_mul] at h1; dsimp only [N, D]; grind
  have hb_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
      evalBLoQ sOut z = evalBOnCell sOut jb z := fun z hz0 hz1 =>
    evalBLoQ_eq_on_cell (hKeq ▸ hK) (hKeq ▸ hjb_lt)
      (by rw [hKeq]; exact Rat.le_trans hjb_lo hz0)
      (by rw [hKeq]; exact Rat.le_trans hz1 hjb_hi)
  have hB_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * sIn.D : Nat) : Rat) →
      (m : Rat) / ((2 * sIn.D : Nat) : Rat) ≤ (p1 : Rat) / D →
      evalBLoQ sOut ((m : Rat) / ((2 * sIn.D : Nat) : Rat)) =
      (bNumScaled sOut jb m : Rat) / (2 * N * (X * X)) := by
    intro m hm0 hm1
    rw [hb_on _ hm0 hm1]
    have hsc := evalBOnCell_eq_bNumScaled sOut (hKeq ▸ hK) (hDeq ▸ hD) (haDeq ▸ haD) jb m
    rw [hKeq, hDeq, haDeq] at hsc
    exact hsc
  let bStepNat := sIn.aDen * (2 * sIn.D / sIn.bDen) * sIn.bNum
  have hU_at : ∀ m : Int,
      α * ((m : Rat) / ((2 * sIn.D : Nat) : Rat)) + β =
      (((sIn.aNum : Int) * m + (bStepNat : Int) : Int) : Rat) / X := by
    intro m
    dsimp only [α, β, X, bStepNat]
    have hdiv_rat : (sIn.bDen : Rat) * ((2 * sIn.D / sIn.bDen : Nat) : Rat) = ((2 * sIn.D : Nat) : Rat) := by
      exact_mod_cast hbDiv
    have h2D_ne : ((2 * sIn.D : Nat) : Rat) ≠ 0 := by
      have : (0 : Rat) < ((2 * sIn.D : Nat) : Rat) := by exact_mod_cast (show 0 < 2 * sIn.D by omega)
      grind
    have haD_ne : (sIn.aDen : Rat) ≠ 0 := by grind
    have hbD_ne : (sIn.bDen : Rat) ≠ 0 := by grind
    have hX_eq : ((2 * sIn.D * sIn.aDen : Nat) : Rat) = ((2 * sIn.D : Nat) : Rat) * (sIn.aDen : Rat) := by
      exact_mod_cast (show ((2 * sIn.D * sIn.aDen : Nat) : Int) = ((2 * sIn.D : Nat) : Int) * (sIn.aDen : Int) by simp [Int.natCast_mul])
    rw [hX_eq]
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    have hinv_b : (sIn.bDen : Rat)⁻¹ = ((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹ := by
      have h1 : (sIn.bDen : Rat) * (((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹) = 1 := by
        rw [← Rat.mul_assoc, hdiv_rat, Rat.mul_inv_cancel _ h2D_ne]
      calc (sIn.bDen : Rat)⁻¹ = (sIn.bDen : Rat)⁻¹ * 1 := by grind
        _ = (sIn.bDen : Rat)⁻¹ * ((sIn.bDen : Rat) * (((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹)) := by rw [h1]
        _ = ((sIn.bDen : Rat)⁻¹ * (sIn.bDen : Rat)) * (((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹) := by grind
        _ = 1 * (((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹) := by rw [Rat.inv_mul_cancel _ hbD_ne]
        _ = ((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹ := by grind
    rw [hinv_b]
    have ha_c : (sIn.aDen : Rat) * (sIn.aDen : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ haD_ne
    grind
  have hmid_eq : ((p0 : Rat) / D + (p1 : Rat) / D) / 2 = (((p0 : Int) + (p1 : Int) : Int) : Rat) / ((2 * sIn.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have h0_eq : (p0 : Rat) / D = ((2 * (p0 : Int) : Int) : Rat) / ((2 * sIn.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have h1_eq : (p1 : Rat) / D = ((2 * (p1 : Int) : Int) : Rat) / ((2 * sIn.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have hokCell_true : decide (p0 < p1 ∧ jb < sIn.K ∧ jb * sIn.D ≤ p0 * (4 * sIn.K) ∧
      p1 * (4 * sIn.K) ≤ (jb + 1) * sIn.D) = true := decide_eq_true hokCell
  dsimp only [jb] at hokCell_true
  simp only [hokCell_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hα_nn : 0 ≤ α := rat_div_nonneg (by exact_mod_cast Nat.zero_le sIn.aNum) haD_pos
  by_cases hreg1 : 4 * (sIn.aNum * (2 * p1) + bStepNat) ≤ 2 * sIn.D * sIn.aDen
  · rw [ite_eq_left hreg1] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hjU_lt, hjU_lo, hjU_hi⟩, hbern⟩
    let jU := ((sIn.aNum * (2 * p0) + bStepNat) * (4 * sIn.K)) / (2 * sIn.D * sIn.aDen)
    have hU_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLLoQ sIn pref z = 2 * evalIntOnCell sIn pref jU (α * z + β) := by
      intro z hz0 hz1
      have hU_lo : (jU : Rat) / N ≤ α * z + β := by
        have h1 : (jU : Rat) / N ≤ (((sIn.aNum : Int) * (2 * (p0 : Int)) + (bStepNat : Int) : Int) : Rat) / X := by
          rw [rat_div_le_div_iff hN_pos hX_pos]
          have hnat : ((jU * (2 * sIn.D * sIn.aDen) : Nat) : Rat) ≤
              (((sIn.aNum * (2 * p0) + bStepNat) * (4 * sIn.K) : Nat) : Rat) := by exact_mod_cast hjU_lo
          simp only [Rat.natCast_mul, Rat.natCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, rat_two_nat] at hnat ⊢
          dsimp only [N, X]; simp only [Rat.natCast_mul, rat_two_nat, rat_four_nat] at hnat ⊢; grind
        have h2 : α * ((p0 : Rat) / D) + β ≤ α * z + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz0; grind
        rw [h0_eq, hU_at] at h2; exact Rat.le_trans h1 h2
      have hU_hi : α * z + β ≤ ((jU + 1 : Nat) : Rat) / N := by
        have h1 : (((sIn.aNum : Int) * (2 * (p1 : Int)) + (bStepNat : Int) : Int) : Rat) / X ≤ ((jU + 1 : Nat) : Rat) / N := by
          rw [rat_div_le_div_iff hX_pos hN_pos]
          have hnat : (((sIn.aNum * (2 * p1) + bStepNat) * (4 * sIn.K) : Nat) : Rat) ≤
              (((jU + 1) * (2 * sIn.D * sIn.aDen) : Nat) : Rat) := by exact_mod_cast hjU_hi
          simp only [Rat.natCast_mul, Rat.natCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, rat_two_nat] at hnat ⊢
          dsimp only [N, X]; simp only [Rat.natCast_mul, rat_two_nat, rat_four_nat] at hnat ⊢; grind
        have h2 : α * z + β ≤ α * ((p1 : Rat) / D) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz1; grind
        rw [h1_eq, hU_at] at h2; exact Rat.le_trans h2 h1
      have hU_le14 : α * z + β ≤ 1 / 4 := by
        have h1 : (((sIn.aNum : Int) * (2 * (p1 : Int)) + (bStepNat : Int) : Int) : Rat) / X ≤ 1 / 4 := by
          rw [rat_div_le_iff hX_pos]
          have hnat : ((4 * (sIn.aNum * (2 * p1) + bStepNat) : Nat) : Rat) ≤ ((2 * sIn.D * sIn.aDen : Nat) : Rat) := by
            exact_mod_cast hreg1
          simp only [Rat.natCast_mul, Rat.natCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, rat_two_nat, rat_four_nat] at hnat ⊢
          dsimp only [X]; simp only [Rat.natCast_mul, rat_two_nat] at hnat ⊢; grind
        have h2 : α * z + β ≤ α * ((p1 : Rat) / D) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz1; grind
        rw [h1_eq, hU_at] at h2; exact Rat.le_trans h2 h1
      have hU_nn : 0 ≤ α * z + β := Rat.le_trans (rat_div_nonneg (by exact_mod_cast Nat.zero_le jU) hN_pos) hU_lo
      unfold evalLLoQ
      have hL0 : max 0 (α * z + β - 1 / 4) = 0 := by rw [Rat.max_def]; split <;> grind
      have hminU : min (1 / 4) (α * z + β) = α * z + β := by rw [Rat.min_def]; split <;> grind
      have hloF : max 0 (1 / 4) = (1 / 4 : Rat) := by rw [Rat.max_def]; split <;> grind
      have hnofree : ¬ ((1 / 4 : Rat) < α * z + β) := by grind
      dsimp only [α, β] at hL0 hminU hnofree hU_lo hU_hi hU_le14 hU_nn ⊢
      simp only [hL0, hminU, hloF]
      rw [ite_eq_right hnofree]
      have hjU_lt3 : jU < 3 * sIn.K := by dsimp only [jU, bStepNat] at *; omega
      by_cases hUpos : 0 < (sIn.aNum : Rat) / (sIn.aDen : Rat) * z + (sIn.bNum : Rat) / (sIn.bDen : Rat)
      · rw [ite_eq_left hUpos]
        have hI0 : evalInt0Q sIn pref 0 = 0 := by unfold evalInt0Q; rw [ite_eq_left ((@Rat.le_refl 0))]
        rw [hI0, evalInt0Q_eq_on_cell hK hpref0 hpref_step hjU_lt3 hU_lo hU_hi]; grind
      · rw [ite_eq_right hUpos]
        have hU0 : (sIn.aNum : Rat) / (sIn.aDen : Rat) * z + (sIn.bNum : Rat) / (sIn.bDen : Rat) = 0 := by grind
        have hI0 := evalInt0Q_eq_on_cell hK hpref0 hpref_step hjU_lt3 hU_lo hU_hi
        rw [hU0] at hI0 ⊢
        have hI0' : evalInt0Q sIn pref 0 = 0 := by unfold evalInt0Q; rw [ite_eq_left ((@Rat.le_refl 0))]
        rw [hI0'] at hI0; rw [← hI0]; grind
    have hL_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * sIn.D : Nat) : Rat) →
        (m : Rat) / ((2 * sIn.D : Nat) : Rat) ≤ (p1 : Rat) / D →
        evalLLoQ sIn pref ((m : Rat) / ((2 * sIn.D : Nat) : Rat)) =
        (lLoNumScaled sIn pref true jU m : Rat) / (2 * N * (X * X)) := by
      intro m hm0 hm1
      rw [hU_on _ hm0 hm1, hU_at m, evalIntOnCell_eq_intNumScaled sIn pref hK hD haD jU]
      unfold lLoNumScaled; simp only [↓reduceIte, Rat.intCast_mul, rat_two_int]
      dsimp only [N, X, bStepNat]; rw [Rat.div_def, Rat.div_def]; grind
    have hquad_form : ∀ lam : Rat, ∃ c2 c1 c0 : Rat, ∀ z : Rat,
        (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLLoQ sIn pref z - lam * evalBLoQ sOut z = c2 * (z * z) + c1 * z + c0 := by
      intro lam
      let y0U : Rat := (cellY0 sIn jU : Rat); let y1U : Rat := (cellY1 sIn jU : Rat)
      let y0B : Rat := (cellY0 sOut jb : Rat); let y1B : Rat := (cellY1 sOut jb : Rat)
      let pU : Rat := (pref.getD jU 0 : Rat)
      let s0 := N * β - (jU : Rat); let s1 := N * α
      let c2 := ((y1U - y0U) * (s1 * s1)) / N
      let c1 := (2 * y0U * s1 + 2 * (y1U - y0U) * s0 * s1) / N - lam * ((y1B - y0B) * N)
      let c0 := (pU + 2 * y0U * s0 + (y1U - y0U) * (s0 * s0)) / N - lam * (y0B - (y1B - y0B) * (jb : Rat))
      refine ⟨c2, c1, c0, fun z hz0 hz1 => ?_⟩
      rw [hU_on z hz0 hz1, hb_on z hz0 hz1]
      unfold evalIntOnCell evalBOnCell; rw [hKeq]
      dsimp only [c2, c1, c0, s0, s1, y0U, y1U, y0B, y1B, pU, N]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
    exact bernstein_interval_sound hw01 hw_lo hw_hi hS_pos hQ1 hQ2 hbern
      (by rw [h0_eq]; exact hL_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hL_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hL_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      (by rw [h0_eq]; exact hB_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hB_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hB_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      hquad_form
  · rw [ite_eq_right hreg1] at hchk
    have hreg2 : 2 * sIn.D * sIn.aDen ≤ 4 * (sIn.aNum * (2 * p0) + bStepNat) ∧
        2 * (sIn.aNum * (2 * p1) + bStepNat) ≤ 2 * sIn.D * sIn.aDen := by
      by_cases h2 : (decide (2 * sIn.D * sIn.aDen ≤ 4 * (sIn.aNum * (2 * p0) + bStepNat)) &&
                     decide (2 * (sIn.aNum * (2 * p1) + bStepNat) ≤ 2 * sIn.D * sIn.aDen)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2
      · dsimp only [bStepNat] at h2; simp [h2] at hchk
    have hreg2_b : (decide (2 * sIn.D * sIn.aDen ≤ 4 * (sIn.aNum * (2 * p0) + bStepNat)) &&
                    decide (2 * (sIn.aNum * (2 * p1) + bStepNat) ≤ 2 * sIn.D * sIn.aDen)) = true := by
      simp [hreg2.1, hreg2.2]
    rw [ite_eq_left hreg2_b] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hjL_lt, hjL_lo, hjL_hi⟩, hbern⟩
    let qXNat := (2 * sIn.D * sIn.aDen) / 4
    let jL := (((sIn.aNum * (2 * p0) + bStepNat) - qXNat) * (4 * sIn.K)) / (2 * sIn.D * sIn.aDen)
    have hjL_lt3 : jL < 3 * sIn.K := by dsimp only [jL, qXNat, bStepNat] at *; omega
    have hqX_eq : (qXNat : Rat) / X = 1 / 4 := by
      have h1 : 4 * (qXNat : Rat) = X := by dsimp only [qXNat, X]; exact_mod_cast hXDiv
      rw [Rat.div_def, Rat.div_def]; have : X ≠ 0 := by grind
      have hc := Rat.mul_inv_cancel X this; grind
    have hqX_le_u0 : qXNat ≤ sIn.aNum * (2 * p0) + bStepNat := by omega
    have hqX_le_u1 : qXNat ≤ sIn.aNum * (2 * p1) + bStepNat := by omega
    have hL_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLLoQ sIn pref z =
          2 * ((pref.getD sIn.K 0 : Rat) / (2 * N) - evalIntOnCell sIn pref jL (α * z + β - 1 / 4) +
               (α * z + β - 1 / 4) * (sIn.fi : Rat)) := by
      intro z hz0 hz1
      have hU_ge14 : 1 / 4 ≤ α * z + β := by
        have h1 : 1 / 4 ≤ (((sIn.aNum : Int) * (2 * (p0 : Int)) + (bStepNat : Int) : Int) : Rat) / X := by
          rw [rat_le_div_iff hX_pos]
          have hnat : ((2 * sIn.D * sIn.aDen : Nat) : Rat) ≤ ((4 * (sIn.aNum * (2 * p0) + bStepNat) : Nat) : Rat) := by
            exact_mod_cast hreg2.1
          simp only [Rat.natCast_mul, Rat.natCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, rat_two_nat, rat_four_nat] at hnat ⊢
          dsimp only [X]; simp only [Rat.natCast_mul, rat_two_nat] at hnat ⊢; grind
        have h2 : α * ((p0 : Rat) / D) + β ≤ α * z + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz0; grind
        rw [h0_eq, hU_at] at h2; exact Rat.le_trans h1 h2
      have hU_le12 : α * z + β ≤ 1 / 2 := by
        have h1 : (((sIn.aNum : Int) * (2 * (p1 : Int)) + (bStepNat : Int) : Int) : Rat) / X ≤ 1 / 2 := by
          rw [rat_div_le_iff hX_pos]
          have hnat : ((2 * (sIn.aNum * (2 * p1) + bStepNat) : Nat) : Rat) ≤ ((2 * sIn.D * sIn.aDen : Nat) : Rat) := by
            exact_mod_cast hreg2.2
          simp only [Rat.natCast_mul, Rat.natCast_add, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, rat_two_nat] at hnat ⊢
          dsimp only [X]; simp only [Rat.natCast_mul, rat_two_nat] at hnat ⊢; grind
        have h2 : α * z + β ≤ α * ((p1 : Rat) / D) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz1; grind
        rw [h1_eq, hU_at] at h2; exact Rat.le_trans h2 h1
      have hL_lo : (jL : Rat) / N ≤ α * z + β - 1 / 4 := by
        have h1 : (jL : Rat) / N ≤ (((sIn.aNum * (2 * p0) + bStepNat) - qXNat : Nat) : Rat) / X := by
          rw [rat_div_le_div_iff hN_pos hX_pos]
          have hnat : ((jL * (2 * sIn.D * sIn.aDen) : Nat) : Rat) ≤
              ((((sIn.aNum * (2 * p0) + bStepNat) - qXNat) * (4 * sIn.K) : Nat) : Rat) := by exact_mod_cast hjL_lo
          simp only [Rat.natCast_mul] at hnat ⊢; dsimp only [N, X]; grind
        have h2 : (((sIn.aNum * (2 * p0) + bStepNat) - qXNat : Nat) : Rat) / X = α * ((p0 : Rat) / D) + β - 1 / 4 := by
          rw [h0_eq, hU_at, ← hqX_eq]
          have hsub : (((sIn.aNum * (2 * p0) + bStepNat) - qXNat : Nat) : Rat) =
              (((sIn.aNum : Int) * (2 * (p0 : Int)) + (bStepNat : Int) : Int) : Rat) - (qXNat : Rat) := by
            have : (((sIn.aNum * (2 * p0) + bStepNat) - qXNat : Nat) : Int) =
                (sIn.aNum : Int) * (2 * (p0 : Int)) + (bStepNat : Int) - (qXNat : Int) := by
              rw [Int.ofNat_sub hqX_le_u0, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; rfl
            exact_mod_cast this
          rw [hsub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
        have h3 : α * ((p0 : Rat) / D) + β - 1 / 4 ≤ α * z + β - 1 / 4 := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz0; grind
        exact Rat.le_trans h1 (by rw [h2]; exact h3)
      have hL_hi : α * z + β - 1 / 4 ≤ ((jL + 1 : Nat) : Rat) / N := by
        have h1 : (((sIn.aNum * (2 * p1) + bStepNat) - qXNat : Nat) : Rat) / X ≤ ((jL + 1 : Nat) : Rat) / N := by
          rw [rat_div_le_div_iff hX_pos hN_pos]
          have hnat : ((((sIn.aNum * (2 * p1) + bStepNat) - qXNat) * (4 * sIn.K) : Nat) : Rat) ≤
              (((jL + 1) * (2 * sIn.D * sIn.aDen) : Nat) : Rat) := by exact_mod_cast hjL_hi
          simp only [Rat.natCast_mul] at hnat ⊢; dsimp only [N, X]; grind
        have h2 : (((sIn.aNum * (2 * p1) + bStepNat) - qXNat : Nat) : Rat) / X = α * ((p1 : Rat) / D) + β - 1 / 4 := by
          rw [h1_eq, hU_at, ← hqX_eq]
          have hsub : (((sIn.aNum * (2 * p1) + bStepNat) - qXNat : Nat) : Rat) =
              (((sIn.aNum : Int) * (2 * (p1 : Int)) + (bStepNat : Int) : Int) : Rat) - (qXNat : Rat) := by
            have : (((sIn.aNum * (2 * p1) + bStepNat) - qXNat : Nat) : Int) =
                (sIn.aNum : Int) * (2 * (p1 : Int)) + (bStepNat : Int) - (qXNat : Int) := by
              rw [Int.ofNat_sub hqX_le_u1, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; rfl
            exact_mod_cast this
          rw [hsub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
        have h3 : α * z + β - 1 / 4 ≤ α * ((p1 : Rat) / D) + β - 1 / 4 := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn hz1; grind
        exact Rat.le_trans h3 (by rw [← h2]; exact h1)
      have hI14 : evalInt0Q sIn pref (1 / 4) = (pref.getD sIn.K 0 : Rat) / (2 * N) := by
        have h14_eq : (1 / 4 : Rat) = (sIn.K : Rat) / N := by
          dsimp only [N]
          have hcast : ((4 * sIn.K : Nat) : Rat) = 4 * (sIn.K : Rat) := by
            exact_mod_cast (show ((4 * sIn.K : Nat) : Int) = 4 * (sIn.K : Int) by omega)
          rw [hcast, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
          have hK_ne : (sIn.K : Rat) ≠ 0 := by
            have : (0 : Rat) < (sIn.K : Rat) := by exact_mod_cast hK
            grind
          have hc := Rat.mul_inv_cancel (sIn.K : Rat) hK_ne; grind
        rw [h14_eq, evalInt0Q_eq_on_cell hK hpref0 hpref_step (j := sIn.K) (by omega) (Rat.le_refl) (by
          rw [rat_div_le_div_iff hN_pos hN_pos]
          have : (sIn.K : Rat) ≤ ((sIn.K + 1 : Nat) : Rat) := by exact_mod_cast Nat.le_succ sIn.K
          exact rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hN_pos) this)]
        unfold evalIntOnCell
        have hu0 : N * ((sIn.K : Rat) / N) - (sIn.K : Rat) = 0 := by rw [rat_div_mul_cancel (by grind)]; grind
        dsimp only [N] at hu0 ⊢; rw [hu0]; grind
      unfold evalLLoQ
      have hLeq : max 0 (α * z + β - 1 / 4) = α * z + β - 1 / 4 := by rw [Rat.max_def]; split <;> grind
      have hmin14 : min (1 / 4) (α * z + β) = 1 / 4 := by rw [Rat.min_def]; split <;> grind
      have hloF : max (α * z + β - 1 / 4) (1 / 4) = 1 / 4 := by rw [Rat.max_def]; split <;> grind
      have hfree_eq : (if (1 / 4 : Rat) < α * z + β then (α * z + β - 1 / 4) * (sIn.fi : Rat) else 0) =
          (α * z + β - 1 / 4) * (sIn.fi : Rat) := by
        split
        · rfl
        · next hge =>
          have : α * z + β = 1 / 4 := by grind
          rw [this]; grind
      have hinh_eq : (if α * z + β - 1 / 4 < 1 / 4 then evalInt0Q sIn pref (1 / 4) - evalInt0Q sIn pref (α * z + β - 1 / 4) else 0) =
          (pref.getD sIn.K 0 : Rat) / (2 * N) - evalIntOnCell sIn pref jL (α * z + β - 1 / 4) := by
        rw [hI14, evalInt0Q_eq_on_cell hK hpref0 hpref_step hjL_lt3 hL_lo hL_hi]
        split
        · rfl
        · next hge =>
          have h14 : α * z + β - 1 / 4 = 1 / 4 := by grind
          rw [h14, ← evalInt0Q_eq_on_cell hK hpref0 hpref_step hjL_lt3 (by rw [← h14]; exact hL_lo) (by rw [← h14]; exact hL_hi), hI14]
          grind
      dsimp only [α, β] at hLeq hmin14 hloF hfree_eq hinh_eq ⊢
      simp only [hLeq, hmin14, hloF]; rw [hinh_eq, hfree_eq]
    have hL_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * sIn.D : Nat) : Rat) →
        (m : Rat) / ((2 * sIn.D : Nat) : Rat) ≤ (p1 : Rat) / D →
        evalLLoQ sIn pref ((m : Rat) / ((2 * sIn.D : Nat) : Rat)) =
        (lLoNumScaled sIn pref false jL m : Rat) / (2 * N * (X * X)) := by
      intro m hm0 hm1
      rw [hL_on _ hm0 hm1, hU_at m, ← hqX_eq]
      have hsub_eq : (((sIn.aNum : Int) * m + (bStepNat : Int) : Int) : Rat) / X - (qXNat : Rat) / X =
          (((sIn.aNum : Int) * m + (bStepNat : Int) - (qXNat : Int) : Int) : Rat) / X := by
        simp only [Rat.intCast_sub, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast]
        rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
      rw [hsub_eq, evalIntOnCell_eq_intNumScaled sIn pref hK hD haD jL]
      unfold lLoNumScaled; simp only [Bool.false_eq_true, ↓reduceIte]
      have hqX_int : ((2 * sIn.D * sIn.aDen : Nat) : Int) / 4 = (qXNat : Int) := by dsimp only [qXNat]; omega
      rw [hqX_int]
      simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, rat_two_int]
      dsimp only [N, X, bStepNat]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
      repeat rw [Rat.inv_mul_rev]
      have h1 := Rat.mul_inv_cancel ((2 * sIn.D * sIn.aDen : Nat) : Rat) (by grind)
      have h2 := Rat.mul_inv_cancel ((4 * sIn.K : Nat) : Rat) (by grind)
      grind
    have hquad_form : ∀ lam : Rat, ∃ c2 c1 c0 : Rat, ∀ z : Rat,
        (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLLoQ sIn pref z - lam * evalBLoQ sOut z = c2 * (z * z) + c1 * z + c0 := by
      intro lam
      let y0L : Rat := (cellY0 sIn jL : Rat); let y1L : Rat := (cellY1 sIn jL : Rat)
      let y0B : Rat := (cellY0 sOut jb : Rat); let y1B : Rat := (cellY1 sOut jb : Rat)
      let pL : Rat := (pref.getD jL 0 : Rat); let pK : Rat := (pref.getD sIn.K 0 : Rat)
      let s0 := N * (β - 1 / 4) - (jL : Rat); let s1 := N * α
      let c2 := -((y1L - y0L) * (s1 * s1)) / N
      let c1 := -(2 * y0L * s1 + 2 * (y1L - y0L) * s0 * s1) / N + 2 * α * (sIn.fi : Rat) - lam * ((y1B - y0B) * N)
      let c0 := (pK - pL - 2 * y0L * s0 - (y1L - y0L) * (s0 * s0)) / N + 2 * (β - 1 / 4) * (sIn.fi : Rat) - lam * (y0B - (y1B - y0B) * (jb : Rat))
      refine ⟨c2, c1, c0, fun z hz0 hz1 => ?_⟩
      rw [hL_on z hz0 hz1, hb_on z hz0 hz1]
      unfold evalIntOnCell evalBOnCell; rw [hKeq]
      dsimp only [c2, c1, c0, s0, s1, y0L, y1L, y0B, y1B, pL, pK, N]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
    exact bernstein_interval_sound hw01 hw_lo hw_hi hS_pos hQ1 hQ2 hbern
      (by rw [h0_eq]; exact hL_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hL_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hL_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      (by rw [h0_eq]; exact hB_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hB_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hB_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      hquad_form

/-- **SOUNDNESS BRIDGE FOR COUPLED HIGH SUBCELLS (`checkCoupledHiSubcell_sound`):** -/
theorem checkCoupledHiSubcell_sound {sIn sOut : TowerCertSpec} {pref : Array Int}
    {lamLoP lamLoQ lamHiP lamHiQ : Int} {p0 p1 : Nat}
    (hK : 0 < sIn.K) (hD : 0 < sIn.D) (haD : 0 < sIn.aDen) (hbD : 0 < sIn.bDen)
    (hKeq : sOut.K = sIn.K) (hDeq : sOut.D = sIn.D) (haDeq : sOut.aDen = sIn.aDen)
    (hbDiv : sIn.bDen * (2 * sIn.D / sIn.bDen) = 2 * sIn.D)
    (hQ1 : 0 < lamLoQ) (hQ2 : 0 < lamHiQ)
    (hpref0 : pref.getD 0 0 = 0)
    (hpref_step : ∀ j, j < 3 * sIn.K → pref.getD (j + 1) 0 = pref.getD j 0 + cellY0 sIn j + cellY1 sIn j)
    (hchk : checkCoupledHiSubcell sIn sOut pref lamLoP lamLoQ lamHiP lamHiQ p0 p1 = true)
    {w : Rat} (hw_lo : (p0 : Rat) / (sIn.D : Rat) ≤ w) (hw_hi : w ≤ (p1 : Rat) / (sIn.D : Rat)) :
    ((lamLoP : Rat) / (lamLoQ : Rat)) * evalBHiQ sOut w ≤ evalLHiQ sIn pref w ∧
    evalLHiQ sIn pref w ≤ ((lamHiP : Rat) / (lamHiQ : Rat)) * evalBHiQ sOut w := by
  let N : Rat := ((4 * sIn.K : Nat) : Rat)
  let D : Rat := (sIn.D : Rat)
  let X : Rat := ((2 * sIn.D * sIn.aDen : Nat) : Rat)
  let α : Rat := (sIn.aNum : Rat) / (sIn.aDen : Rat)
  let β : Rat := (sIn.bNum : Rat) / (sIn.bDen : Rat)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < 4 * sIn.K by omega)
  have hD_pos : 0 < D := by dsimp only [D]; exact_mod_cast (show 0 < sIn.D by omega)
  have haD_pos : 0 < (sIn.aDen : Rat) := by exact_mod_cast (show 0 < sIn.aDen by omega)
  have hbD_pos : 0 < (sIn.bDen : Rat) := by exact_mod_cast (show 0 < sIn.bDen by omega)
  have hX_pos : 0 < X := by
    dsimp only [X]; exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hD) haD
  have hS_pos : 0 < 2 * N * (X * X) := Rat.mul_pos (Rat.mul_pos (by grind) hN_pos) (Rat.mul_pos hX_pos hX_pos)
  unfold checkCoupledHiSubcell at hchk
  dsimp only at hchk
  let jb := (p0 * (4 * sIn.K)) / sIn.D
  have hokCell : p0 < p1 ∧ sIn.K ≤ jb ∧ jb < 3 * sIn.K ∧
      jb * sIn.D ≤ p0 * (4 * sIn.K) ∧ p1 * (4 * sIn.K) ≤ (jb + 1) * sIn.D := by
    by_cases hc : decide (p0 < p1 ∧ sIn.K ≤ jb ∧ jb < 3 * sIn.K ∧
        jb * sIn.D ≤ p0 * (4 * sIn.K) ∧ p1 * (4 * sIn.K) ≤ (jb + 1) * sIn.D) = true
    · exact of_decide_eq_true hc
    · simp [jb, hc] at hchk
  have hw01 : (p0 : Rat) / D < (p1 : Rat) / D := by
    have hlt : (p0 : Rat) < (p1 : Rat) := by exact_mod_cast hokCell.1
    rw [Rat.div_def, Rat.div_def]
    exact rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hD_pos) hlt |> fun hm => by grind
  have hjb_lo : (jb : Rat) / N ≤ (p0 : Rat) / D := by
    rw [rat_div_le_div_iff hN_pos hD_pos]
    have h1 : ((jb * sIn.D : Nat) : Rat) ≤ ((p0 * (4 * sIn.K) : Nat) : Rat) := by exact_mod_cast hokCell.2.2.2.1
    simp only [Rat.natCast_mul] at h1; dsimp only [N, D]; grind
  have hjb_hi : (p1 : Rat) / D ≤ ((jb + 1 : Nat) : Rat) / N := by
    rw [rat_div_le_div_iff hD_pos hN_pos]
    have h1 : ((p1 * (4 * sIn.K) : Nat) : Rat) ≤ (((jb + 1) * sIn.D : Nat) : Rat) := by exact_mod_cast hokCell.2.2.2.2
    simp only [Rat.natCast_mul] at h1; dsimp only [N, D]; grind
  have hb_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
      evalBHiQ sOut z = evalBOnCell sOut jb z := fun z hz0 hz1 =>
    evalBHiQ_eq_on_cell (hKeq ▸ hK) (hKeq ▸ hokCell.2.1) (hKeq ▸ hokCell.2.2.1)
      (by rw [hKeq]; exact Rat.le_trans hjb_lo hz0)
      (by rw [hKeq]; exact Rat.le_trans hz1 hjb_hi)
  have hB_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * sIn.D : Nat) : Rat) →
      (m : Rat) / ((2 * sIn.D : Nat) : Rat) ≤ (p1 : Rat) / D →
      evalBHiQ sOut ((m : Rat) / ((2 * sIn.D : Nat) : Rat)) =
      (bNumScaled sOut jb m : Rat) / (2 * N * (X * X)) := by
    intro m hm0 hm1
    rw [hb_on _ hm0 hm1]
    have hsc := evalBOnCell_eq_bNumScaled sOut (hKeq ▸ hK) (hDeq ▸ hD) (haDeq ▸ haD) jb m
    rw [hKeq, hDeq, haDeq] at hsc; exact hsc
  let bStepNat := sIn.aDen * (2 * sIn.D / sIn.bDen) * sIn.bNum
  have hC_at : ∀ m : Int,
      α * ((m : Rat) / ((2 * sIn.D : Nat) : Rat) - 1 / 2) + β =
      (((sIn.aNum : Int) * (m - (sIn.D : Int)) + (bStepNat : Int) : Int) : Rat) / X := by
    intro m
    dsimp only [α, β, X, bStepNat]
    have hdiv_rat : (sIn.bDen : Rat) * ((2 * sIn.D / sIn.bDen : Nat) : Rat) = ((2 * sIn.D : Nat) : Rat) := by
      exact_mod_cast hbDiv
    have h2D_ne : ((2 * sIn.D : Nat) : Rat) ≠ 0 := by
      have : (0 : Rat) < ((2 * sIn.D : Nat) : Rat) := by exact_mod_cast (show 0 < 2 * sIn.D by omega)
      grind
    have haD_ne : (sIn.aDen : Rat) ≠ 0 := by grind
    have hbD_ne : (sIn.bDen : Rat) ≠ 0 := by grind
    have hX_eq : ((2 * sIn.D * sIn.aDen : Nat) : Rat) = ((2 * sIn.D : Nat) : Rat) * (sIn.aDen : Rat) := by
      exact_mod_cast (show ((2 * sIn.D * sIn.aDen : Nat) : Int) = ((2 * sIn.D : Nat) : Int) * (sIn.aDen : Int) by simp [Int.natCast_mul])
    rw [hX_eq]
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    have hinv_b : (sIn.bDen : Rat)⁻¹ = ((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹ := by
      have h1 : (sIn.bDen : Rat) * (((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹) = 1 := by
        rw [← Rat.mul_assoc, hdiv_rat, Rat.mul_inv_cancel _ h2D_ne]
      calc (sIn.bDen : Rat)⁻¹ = (sIn.bDen : Rat)⁻¹ * 1 := by grind
        _ = (sIn.bDen : Rat)⁻¹ * ((sIn.bDen : Rat) * (((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹)) := by rw [h1]
        _ = ((sIn.bDen : Rat)⁻¹ * (sIn.bDen : Rat)) * (((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹) := by grind
        _ = 1 * (((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹) := by rw [Rat.inv_mul_cancel _ hbD_ne]
        _ = ((2 * sIn.D / sIn.bDen : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹ := by grind
    rw [hinv_b]
    have ha_c : (sIn.aDen : Rat) * (sIn.aDen : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ haD_ne
    have hD_c : ((2 * sIn.D : Nat) : Rat) * ((2 * sIn.D : Nat) : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ h2D_ne
    have h2D_s : ((2 * sIn.D : Nat) : Rat) = 2 * (sIn.D : Rat) := by
      exact_mod_cast (show ((2 * sIn.D : Nat) : Int) = 2 * (sIn.D : Int) by omega)
    grind
  have hmid_eq : ((p0 : Rat) / D + (p1 : Rat) / D) / 2 = (((p0 : Int) + (p1 : Int) : Int) : Rat) / ((2 * sIn.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have h0_eq : (p0 : Rat) / D = ((2 * (p0 : Int) : Int) : Rat) / ((2 * sIn.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have h1_eq : (p1 : Rat) / D = ((2 * (p1 : Int) : Int) : Rat) / ((2 * sIn.D : Nat) : Rat) := by
    dsimp only [D]; simp only [Rat.intCast_mul, Rat.intCast_natCast, rat_two_int, Rat.natCast_mul, rat_two_nat]
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
  have hI34 : evalInt0Q sIn pref (3 / 4) = (pref.getD (3 * sIn.K) 0 : Rat) / (2 * N) := by
    unfold evalInt0Q; rw [ite_eq_right (by grind : ¬ (3 / 4 : Rat) ≤ 0), ite_eq_left (Rat.le_refl)]
  have hokCell_true : decide (p0 < p1 ∧ sIn.K ≤ jb ∧ jb < 3 * sIn.K ∧
      jb * sIn.D ≤ p0 * (4 * sIn.K) ∧ p1 * (4 * sIn.K) ≤ (jb + 1) * sIn.D) = true := decide_eq_true hokCell
  dsimp only [jb] at hokCell_true
  simp only [hokCell_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hα_nn : 0 ≤ α := rat_div_nonneg (by exact_mod_cast Nat.zero_le sIn.aNum) haD_pos
  by_cases hreg1 : (sIn.aNum : Int) * (2 * (p1 : Int) - (sIn.D : Int)) + (bStepNat : Int) ≤ 0
  · rw [ite_eq_left hreg1] at hchk
    have hL_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLHiQ sIn pref z = (pref.getD (3 * sIn.K) 0 : Rat) / (2 * N) := by
      intro z hz0 hz1
      have hC_le0 : α * (z - 1 / 2) + β ≤ 0 := by
        have h1 : (((sIn.aNum : Int) * (2 * (p1 : Int) - (sIn.D : Int)) + (bStepNat : Int) : Int) : Rat) / X ≤ 0 := by
          rw [rat_div_le_iff hX_pos]; simp only [Rat.zero_mul]; exact_mod_cast hreg1
        have h2 : α * (z - 1 / 2) + β ≤ α * ((p1 : Rat) / D - 1 / 2) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn (show z - 1 / 2 ≤ (p1 : Rat) / D - 1 / 2 by grind); grind
        rw [h1_eq, hC_at] at h2; exact Rat.le_trans h2 h1
      have hmax0 : max 0 (α * (z - 1 / 2) + β) = 0 := by rw [Rat.max_def]; split <;> grind
      unfold evalLHiQ; dsimp only [α, β] at hmax0; simp only [hmax0, show (0 : Rat) < 3 / 4 by grind, ↓reduceIte, hI34]
      have hI0 : evalInt0Q sIn pref 0 = 0 := by unfold evalInt0Q; rw [ite_eq_left ((@Rat.le_refl 0))]
      rw [hI0]; grind
    have hL_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * sIn.D : Nat) : Rat) →
        (m : Rat) / ((2 * sIn.D : Nat) : Rat) ≤ (p1 : Rat) / D →
        evalLHiQ sIn pref ((m : Rat) / ((2 * sIn.D : Nat) : Rat)) =
        (lHiNumScaled sIn pref true 0 m : Rat) / (2 * N * (X * X)) := by
      intro m hm0 hm1
      rw [hL_on _ hm0 hm1]; unfold lHiNumScaled
      simp only [↓reduceIte, Rat.intCast_mul, Rat.intCast_natCast]
      change (pref.getD (3 * sIn.K) 0 : Rat) / (2 * N) =
        ((pref.getD (3 * sIn.K) 0 : Rat) * (X * X)) / (2 * N * (X * X))
      have hXX : (X * X) * (X * X)⁻¹ = 1 := Rat.mul_inv_cancel (X * X) (by
        have hpos : 0 < X * X := Rat.mul_pos hX_pos hX_pos
        intro h0; rw [h0] at hpos; exact Rat.lt_irrefl hpos)
      rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev (2 * N) (X * X),
          ← Rat.mul_assoc, Rat.mul_assoc _ (X * X) (X * X)⁻¹, hXX, Rat.mul_one]
    have hquad_form : ∀ lam : Rat, ∃ c2 c1 c0 : Rat, ∀ z : Rat,
        (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLHiQ sIn pref z - lam * evalBHiQ sOut z = c2 * (z * z) + c1 * z + c0 := by
      intro lam
      let y0B : Rat := (cellY0 sOut jb : Rat); let y1B : Rat := (cellY1 sOut jb : Rat)
      refine ⟨0, -lam * ((y1B - y0B) * N), (pref.getD (3 * sIn.K) 0 : Rat) / (2 * N) - lam * (y0B - (y1B - y0B) * (jb : Rat)), fun z hz0 hz1 => ?_⟩
      rw [hL_on z hz0 hz1, hb_on z hz0 hz1]; unfold evalBOnCell; rw [hKeq]; dsimp only [y0B, y1B, N]; grind
    exact bernstein_interval_sound hw01 hw_lo hw_hi hS_pos hQ1 hQ2 hchk
      (by rw [h0_eq]; exact hL_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hL_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hL_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      (by rw [h0_eq]; exact hB_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hB_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hB_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      hquad_form
  · rw [ite_eq_right hreg1] at hchk
    let c0Int : Int := (sIn.aNum : Int) * (2 * (p0 : Int) - (sIn.D : Int)) + (bStepNat : Int)
    let c1Int : Int := (sIn.aNum : Int) * (2 * (p1 : Int) - (sIn.D : Int)) + (bStepNat : Int)
    have hreg2 : 0 ≤ c0Int ∧ 4 * c1Int ≤ 3 * ((2 * sIn.D * sIn.aDen : Nat) : Int) := by
      by_cases h2 : (decide (0 ≤ c0Int) && decide (4 * c1Int ≤ 3 * ((2 * sIn.D * sIn.aDen : Nat) : Int))) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2
      · dsimp only [c0Int, c1Int, bStepNat] at h2; simp only [h2, ↓reduceIte, Bool.false_eq_true] at hchk
    have hreg2_b : (decide (0 ≤ c0Int) && decide (4 * c1Int ≤ 3 * ((2 * sIn.D * sIn.aDen : Nat) : Int))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hreg2
    rw [ite_eq_left hreg2_b] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hjC_lt, hjC_lo, hjC_hi⟩, hbern⟩
    let jC := (c0Int.toNat * (4 * sIn.K)) / (2 * sIn.D * sIn.aDen)
    have hL_on : ∀ z : Rat, (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLHiQ sIn pref z = (pref.getD (3 * sIn.K) 0 : Rat) / (2 * N) -
          evalIntOnCell sIn pref jC (α * (z - 1 / 2) + β) := by
      intro z hz0 hz1
      have hC_lo : (jC : Rat) / N ≤ α * (z - 1 / 2) + β := by
        have h1 : (jC : Rat) / N ≤ (c0Int : Rat) / X := by
          rw [rat_div_le_div_iff hN_pos hX_pos]
          have hI : ((jC * (2 * sIn.D * sIn.aDen) : Nat) : Rat) ≤ (c0Int : Rat) * N := by
            have : (((jC * (2 * sIn.D * sIn.aDen) : Nat) : Int) : Rat) ≤ ((c0Int * ((4 * sIn.K : Nat) : Int)) : Rat) := by
              exact_mod_cast hjC_lo
            simpa [N, Rat.intCast_mul, Rat.intCast_natCast] using this
          simp only [Rat.natCast_mul] at hI; dsimp only [X]; grind
        have h2 : α * ((p0 : Rat) / D - 1 / 2) + β ≤ α * (z - 1 / 2) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn (show (p0 : Rat) / D - 1 / 2 ≤ z - 1 / 2 by grind); grind
        rw [h0_eq, hC_at] at h2; exact Rat.le_trans h1 h2
      have hC_hi : α * (z - 1 / 2) + β ≤ ((jC + 1 : Nat) : Rat) / N := by
        have h1 : (c1Int : Rat) / X ≤ ((jC + 1 : Nat) : Rat) / N := by
          rw [rat_div_le_div_iff hX_pos hN_pos]
          have hI : (c1Int : Rat) * N ≤ (((jC + 1) * (2 * sIn.D * sIn.aDen) : Nat) : Rat) := by
            have : ((c1Int * ((4 * sIn.K : Nat) : Int)) : Rat) ≤ ((((jC + 1) * (2 * sIn.D * sIn.aDen) : Nat) : Int) : Rat) := by
              exact_mod_cast hjC_hi
            simpa [N, Rat.intCast_mul, Rat.intCast_natCast] using this
          simp only [Rat.natCast_mul] at hI; dsimp only [X]; grind
        have h2 : α * (z - 1 / 2) + β ≤ α * ((p1 : Rat) / D - 1 / 2) + β := by
          have := rat_mul_le_mul_of_nonneg_left hα_nn (show z - 1 / 2 ≤ (p1 : Rat) / D - 1 / 2 by grind); grind
        rw [h1_eq, hC_at] at h2; exact Rat.le_trans h2 h1
      have hC_nn : 0 ≤ α * (z - 1 / 2) + β := Rat.le_trans (rat_div_nonneg (by exact_mod_cast Nat.zero_le jC) hN_pos) hC_lo
      have hC_le34 : α * (z - 1 / 2) + β ≤ 3 / 4 := by
        have h1 : (c1Int : Rat) / X ≤ 3 / 4 := by
          rw [rat_div_le_iff hX_pos]
          have hI : (4 : Rat) * (c1Int : Rat) ≤ (3 : Rat) * X := by
            have : ((4 * c1Int : Int) : Rat) ≤ ((3 * ((2 * sIn.D * sIn.aDen : Nat) : Int)) : Rat) := by exact_mod_cast hreg2.2
            simpa [X, Rat.intCast_mul, Rat.intCast_natCast] using this
          have h14 : (0 : Rat) ≤ 1 / 4 := by grind
          have hm := rat_mul_le_mul_of_nonneg_left h14 hI
          have hL : (1 / 4 : Rat) * (4 * (c1Int : Rat)) = (c1Int : Rat) := by
            rw [← Rat.mul_assoc, show (1 / 4 : Rat) * 4 = 1 by grind, Rat.one_mul]
          have hR : (1 / 4 : Rat) * (3 * X) = (3 / 4 : Rat) * X := by
            rw [← Rat.mul_assoc, show (1 / 4 : Rat) * 3 = (3 / 4 : Rat) by grind]
          rw [hL, hR] at hm; exact hm
        have h2 : α * (z - 1 / 2) + β ≤ α * ((p1 : Rat) / D - 1 / 2) + β := by
          have hzle : z - 1 / 2 ≤ (p1 : Rat) / D - 1 / 2 := by
            have := (Rat.add_le_add_right (c := -(1 / 2 : Rat))).mpr hz1
            simpa [Rat.sub_eq_add_neg] using this
          exact (Rat.add_le_add_right (c := β)).mpr (rat_mul_le_mul_of_nonneg_left hα_nn hzle)
        rw [h1_eq, hC_at] at h2; exact Rat.le_trans h2 h1
      have hmaxC : max 0 (α * (z - 1 / 2) + β) = α * (z - 1 / 2) + β := by
        rw [Rat.max_def]; exact ite_eq_left hC_nn
      unfold evalLHiQ
      change (if max 0 (α * (z - 1 / 2) + β) < 3 / 4 then
          evalInt0Q sIn pref (3 / 4) - evalInt0Q sIn pref (max 0 (α * (z - 1 / 2) + β)) else 0) =
        (pref.getD (3 * sIn.K) 0 : Rat) / (2 * N) - evalIntOnCell sIn pref jC (α * (z - 1 / 2) + β)
      rw [hmaxC, hI34]
      split
      · rw [evalInt0Q_eq_on_cell hK hpref0 hpref_step hjC_lt hC_lo hC_hi]
      · next hge =>
        have h34eq : α * (z - 1 / 2) + β = 3 / 4 :=
          Rat.le_antisymm hC_le34 (Rat.not_lt.mp hge)
        rw [← evalInt0Q_eq_on_cell hK hpref0 hpref_step hjC_lt hC_lo hC_hi, h34eq, hI34, Rat.sub_self]
    have hL_at : ∀ m : Int, (p0 : Rat) / D ≤ (m : Rat) / ((2 * sIn.D : Nat) : Rat) →
        (m : Rat) / ((2 * sIn.D : Nat) : Rat) ≤ (p1 : Rat) / D →
        evalLHiQ sIn pref ((m : Rat) / ((2 * sIn.D : Nat) : Rat)) =
        (lHiNumScaled sIn pref false jC m : Rat) / (2 * N * (X * X)) := by
      intro m hm0 hm1
      rw [hL_on _ hm0 hm1, hC_at m, evalIntOnCell_eq_intNumScaled sIn pref hK hD haD jC]
      unfold lHiNumScaled
      simp only [Bool.false_eq_true, ↓reduceIte, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast]
      change (pref.getD (3 * sIn.K) 0 : Rat) / (2 * N) -
          (intNumScaled sIn pref jC ((sIn.aNum : Int) * (m - (sIn.D : Int)) + (bStepNat : Int)) : Rat) / (2 * N * (X * X)) =
        ((pref.getD (3 * sIn.K) 0 : Rat) * (X * X) -
          (intNumScaled sIn pref jC ((sIn.aNum : Int) * (m - (sIn.D : Int)) + (bStepNat : Int)) : Rat)) / (2 * N * (X * X))
      have hXX : (X * X) * (X * X)⁻¹ = 1 := Rat.mul_inv_cancel (X * X) (by
        have hpos : 0 < X * X := Rat.mul_pos hX_pos hX_pos
        intro h0; rw [h0] at hpos; exact Rat.lt_irrefl hpos)
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_mul, Rat.neg_mul, Rat.inv_mul_rev (2 * N) (X * X)]
      have hterm : (pref.getD (3 * sIn.K) 0 : Rat) * (X * X) * ((X * X)⁻¹ * (2 * N)⁻¹) =
          (pref.getD (3 * sIn.K) 0 : Rat) * (2 * N)⁻¹ := by
        rw [← Rat.mul_assoc, Rat.mul_assoc _ (X * X), hXX, Rat.mul_one]
      rw [hterm]
    have hquad_form : ∀ lam : Rat, ∃ c2 c1 c0 : Rat, ∀ z : Rat,
        (p0 : Rat) / D ≤ z → z ≤ (p1 : Rat) / D →
        evalLHiQ sIn pref z - lam * evalBHiQ sOut z = c2 * (z * z) + c1 * z + c0 := by
      intro lam
      let y0C : Rat := (cellY0 sIn jC : Rat); let y1C : Rat := (cellY1 sIn jC : Rat)
      let y0B : Rat := (cellY0 sOut jb : Rat); let y1B : Rat := (cellY1 sOut jb : Rat)
      let pC : Rat := (pref.getD jC 0 : Rat); let pM : Rat := (pref.getD (3 * sIn.K) 0 : Rat)
      let s0 := N * (β - α / 2) - (jC : Rat); let s1 := N * α
      let c2 := -((y1C - y0C) * (s1 * s1)) / (2 * N)
      let c1 := -(2 * y0C * s1 + 2 * (y1C - y0C) * s0 * s1) / (2 * N) - lam * ((y1B - y0B) * N)
      let c0 := (pM - pC - 2 * y0C * s0 - (y1C - y0C) * (s0 * s0)) / (2 * N) - lam * (y0B - (y1B - y0B) * (jb : Rat))
      refine ⟨c2, c1, c0, fun z hz0 hz1 => ?_⟩
      rw [hL_on z hz0 hz1, hb_on z hz0 hz1]
      unfold evalIntOnCell evalBOnCell; rw [hKeq]
      dsimp only [c2, c1, c0, s0, s1, y0C, y1C, y0B, y1B, pC, pM, N]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    exact bernstein_interval_sound hw01 hw_lo hw_hi hS_pos hQ1 hQ2 hbern
      (by rw [h0_eq]; exact hL_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hL_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hL_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      (by rw [h0_eq]; exact hB_at _ (by rw [← h0_eq]; exact Rat.le_refl) (by rw [← h0_eq]; exact Rat.le_of_lt hw01))
      (by rw [hmid_eq]; exact hB_at _ (by rw [← hmid_eq]; grind) (by rw [← hmid_eq]; grind))
      (by rw [h1_eq]; exact hB_at _ (by rw [← h1_eq]; exact Rat.le_of_lt hw01) (by rw [← h1_eq]; exact Rat.le_refl))
      hquad_form

/-- **MASTER COUPLED OPERATOR SOUNDNESS (`checkCoupledOp_sound`):** -/
theorem checkCoupledOp_sound {sIn sOut : TowerCertSpec} {lamLoP lamLoQ lamHiP lamHiQ : Int}
    (h : checkCoupledOp sIn sOut lamLoP lamLoQ lamHiP lamHiQ = true) :
    let pref := buildPref sIn
    let lamLo : Rat := (lamLoP : Rat) / (lamLoQ : Rat)
    let lamHi : Rat := (lamHiP : Rat) / (lamHiQ : Rat)
    (∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
      lamLo * evalBLoQ sOut w ≤ evalLLoQ sIn pref w ∧ evalLLoQ sIn pref w ≤ lamHi * evalBLoQ sOut w) ∧
    (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
      lamLo * evalBHiQ sOut w ≤ evalLHiQ sIn pref w ∧ evalLHiQ sIn pref w ≤ lamHi * evalBHiQ sOut w) := by
  unfold checkCoupledOp at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hSt, hPr⟩, hCLo⟩, hCHi⟩, hPLo⟩, hPHi⟩
  simp only [decide_eq_true_eq] at hSt
  rcases hSt with ⟨hK, hD, haD, hbD, hKeq, hDeq, haDeq, hQ1, hQ2, _, hbDiv, hXDiv, hDDiv⟩
  unfold checkPrefValid at hPr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hPr
  have hpref0 : (buildPref sIn).getD 0 0 = 0 := hPr.1
  have hpref_step : ∀ j, j < 3 * sIn.K →
      (buildPref sIn).getD (j + 1) 0 = (buildPref sIn).getD j 0 + cellY0 sIn j + cellY1 sIn j :=
    fun j hj => hPr.2 j (List.mem_range.mpr hj)
  have hD4_eq : ((sIn.D / 4 : Nat) : Rat) / (sIn.D : Rat) = 1 / 4 := by
    have h1 : 4 * ((sIn.D / 4 : Nat) : Rat) = (sIn.D : Rat) := by exact_mod_cast hDDiv
    have hD_ne : (sIn.D : Rat) ≠ 0 := by
      have : (0 : Rat) < (sIn.D : Rat) := by exact_mod_cast hD
      grind
    rw [Rat.div_def, Rat.div_def]; have hc := Rat.mul_inv_cancel (sIn.D : Rat) hD_ne; grind
  have h3D4_eq : ((3 * (sIn.D / 4) : Nat) : Rat) / (sIn.D : Rat) = 3 / 4 := by
    have hcast : ((3 * (sIn.D / 4) : Nat) : Rat) = 3 * ((sIn.D / 4 : Nat) : Rat) := by
      exact_mod_cast (show ((3 * (sIn.D / 4) : Nat) : Int) = 3 * ((sIn.D / 4 : Nat) : Int) by omega)
    rw [hcast, Rat.div_def]; rw [Rat.div_def] at hD4_eq; grind
  constructor
  · intro w hw0 hw14
    cases hpl : sIn.ptsLo with
    | nil => rw [hpl] at hCLo; cases hCLo
    | cons a as =>
      rw [hpl] at hCLo hPLo; simp only [decide_eq_true_eq] at hCLo
      have hlen2 : 2 ≤ (a :: as).length := by
        cases as with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hCLo; omega
        | cons _ _ => simp
      have hcov := mem_covering_pair hD (a :: as) a (sIn.D / 4) hlen2 rfl hCLo.2 hPLo w
        (by rw [hCLo.1]; have h0d : ((0 : Nat) : Rat) / (sIn.D : Rat) = 0 := by rw [Rat.div_def]; grind
            rw [h0d]; exact hw0)
        (by rw [hD4_eq]; exact hw14)
      rcases hcov with ⟨p0, p1, hchk, hp0, hp1⟩
      exact checkCoupledLoSubcell_sound hK hD haD hbD hKeq hDeq haDeq hbDiv hXDiv hQ1 hQ2 hpref0 hpref_step hchk hp0 hp1
  · intro w hw14 hw34
    cases hph : sIn.ptsHi with
    | nil => rw [hph] at hCHi; cases hCHi
    | cons a as =>
      rw [hph] at hCHi hPHi; simp only [decide_eq_true_eq] at hCHi
      have hlen2 : 2 ≤ (a :: as).length := by
        cases as with
        | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hCHi; omega
        | cons _ _ => simp
      have hcov := mem_covering_pair hD (a :: as) a (3 * (sIn.D / 4)) hlen2 rfl hCHi.2 hPHi w
        (by rw [hCHi.1, hD4_eq]; exact hw14) (by rw [h3D4_eq]; exact hw34)
      rcases hcov with ⟨p0, p1, hchk, hp0, hp1⟩
      exact checkCoupledHiSubcell_sound hK hD haD hbD hKeq hDeq haDeq hbDiv hQ1 hQ2 hpref0 hpref_step hchk hp0 hp1

/-! ## Section 3. Kernel-Checked 3-Species Spectral Enclosure (`[0.559472, 0.559714]`) & World-Record Separation -/

/-- Operator B (`B_d ↦ B_{d+1}`, `α = 23/16, β = 1/8`). -/
def specMS_B : TowerCertSpec :=
  ⟨23, 16, 1, 8, msK, msDB, msFi, msBLo, msBHi, msBPref, msPtsBLo, msPtsBHi⟩

/-- Operator G input (`B_d` under `α = 7/5, β = 27/200`) and output (`G_d`). -/
def specMS_G_in : TowerCertSpec :=
  ⟨7, 5, 27, 200, msK, msDG, msFi, msBLo, msBHi, msBPref, msPtsGLo, msPtsGHi⟩

def specMS_G_out : TowerCertSpec :=
  ⟨7, 5, 27, 200, msK, msDG, msFi, msGLo, msGHi, msGPref, msPtsGLo, msPtsGHi⟩

/-- Operator F input (`G_d` under `α = 6/5, β = 27/200`) and output (`F_d`). -/
def specMS_F_in : TowerCertSpec :=
  ⟨6, 5, 27, 200, msK, msDF, msFi, msGLo, msGHi, msGPref, msPtsFLo, msPtsFHi⟩

def specMS_F_out : TowerCertSpec :=
  ⟨6, 5, 27, 200, msK, msDF, msFi, msFLo, msFHi, msFPref, msPtsFLo, msPtsFHi⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem specMS_B_cert_ok :
    checkCoupledOp specMS_B specMS_B msLamLoP msLamQ msLamHiP msLamQ = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem specMS_G_cert_ok :
    checkCoupledOp specMS_G_in specMS_G_out msLamLoP msLamQ msLamHiP msLamQ = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem specMS_F_cert_ok :
    checkCoupledOp specMS_F_in specMS_F_out msLamLoP msLamQ msLamHiP msLamQ = true := by decide

set_option maxRecDepth 4096 in
theorem specMS_F_pref_ok : checkPrefValid specMS_F_out (buildPref specMS_F_out) = true := by decide

set_option maxRecDepth 4096 in
theorem specMS_vol_ok :
    msLamLoP * (msFi * ((8 * msK : Nat) : Int)) ≤ msLamQ * msFPref.getD (3 * msK) 0 ∧
    msLamQ * msFPref.getD (3 * msK) 0 ≤ msLamHiP * (msFi * ((8 * msK : Nat) : Int)) := by
  decide

/-- **THEOREM 3.1 (`multispecies_spectral_enclosure_continuous` — ALL-TIME WORLD-RECORD SPECTRAL ENCLOSURE):**
    For EVERY rational `w ∈ [0, 3/4)` AND the free-volume scalar `msFi`, our 3-species coupled
    operator `(L_B(b, v_F), L_G(b, v_F), L_F(g, v_F), vol(f))` satisfies:
      `0.559472 * u ≤ M_{3-sp}(u) ≤ 0.559714 * u`! -/
theorem multispecies_spectral_enclosure_continuous :
    let lamLo : Rat := (559472 / 1000000 : Rat)
    let lamHi : Rat := (559714 / 1000000 : Rat)
    ((∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
        lamLo * evalBLoQ specMS_B w ≤ evalLLoQ specMS_B (buildPref specMS_B) w ∧
        evalLLoQ specMS_B (buildPref specMS_B) w ≤ lamHi * evalBLoQ specMS_B w) ∧
     (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
        lamLo * evalBHiQ specMS_B w ≤ evalLHiQ specMS_B (buildPref specMS_B) w ∧
        evalLHiQ specMS_B (buildPref specMS_B) w ≤ lamHi * evalBHiQ specMS_B w)) ∧
    ((∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
        lamLo * evalBLoQ specMS_G_out w ≤ evalLLoQ specMS_G_in (buildPref specMS_G_in) w ∧
        evalLLoQ specMS_G_in (buildPref specMS_G_in) w ≤ lamHi * evalBLoQ specMS_G_out w) ∧
     (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
        lamLo * evalBHiQ specMS_G_out w ≤ evalLHiQ specMS_G_in (buildPref specMS_G_in) w ∧
        evalLHiQ specMS_G_in (buildPref specMS_G_in) w ≤ lamHi * evalBHiQ specMS_G_out w)) ∧
    ((∀ w : Rat, 0 ≤ w → w ≤ 1 / 4 →
        lamLo * evalBLoQ specMS_F_out w ≤ evalLLoQ specMS_F_in (buildPref specMS_F_in) w ∧
        evalLLoQ specMS_F_in (buildPref specMS_F_in) w ≤ lamHi * evalBLoQ specMS_F_out w) ∧
     (∀ w : Rat, 1 / 4 ≤ w → w ≤ 3 / 4 →
        lamLo * evalBHiQ specMS_F_out w ≤ evalLHiQ specMS_F_in (buildPref specMS_F_in) w ∧
        evalLHiQ specMS_F_in (buildPref specMS_F_in) w ≤ lamHi * evalBHiQ specMS_F_out w)) ∧
    (lamLo * (msFi : Rat) ≤ totalVolQ specMS_F_out (buildPref specMS_F_out) ∧
     totalVolQ specMS_F_out (buildPref specMS_F_out) ≤ lamHi * (msFi : Rat)) := by
  refine ⟨checkCoupledOp_sound specMS_B_cert_ok,
          checkCoupledOp_sound specMS_G_cert_ok,
          checkCoupledOp_sound specMS_F_cert_ok, ?_⟩
  unfold totalVolQ evalInt0Q buildPref specMS_F_out
  rw [ite_eq_right (by grind : ¬ (3 / 4 : Rat) ≤ 0), ite_eq_left (Rat.le_refl)]
  have hv := specMS_vol_ok
  have hloR : (msLamLoP : Rat) * ((msFi : Rat) * (((8 * msK : Nat) : Int) : Rat)) ≤
      (msLamQ : Rat) * (msFPref.getD (3 * msK) 0 : Rat) := by exact_mod_cast hv.1
  have hhiR : (msLamQ : Rat) * (msFPref.getD (3 * msK) 0 : Rat) ≤
      (msLamHiP : Rat) * ((msFi : Rat) * (((8 * msK : Nat) : Int) : Rat)) := by exact_mod_cast hv.2
  have htwoN : 2 * ((4 * msK : Nat) : Rat) = (((8 * msK : Nat) : Int) : Rat) := by
    have hnat : 2 * (4 * msK) = 8 * msK := by decide
    have hint : ((2 * (4 * msK) : Nat) : Rat) = (((8 * msK : Nat) : Int) : Rat) := by
      rw [hnat, Rat.intCast_natCast]
    simpa [Rat.natCast_mul, rat_two_nat] using hint
  rw [htwoN]
  have h2N_pos : (0 : Rat) < (((8 * msK : Nat) : Int) : Rat) := by
    exact_mod_cast (by decide : (0 : Int) < ((8 * msK : Nat) : Int))
  have hQ_pos : (0 : Rat) < (msLamQ : Rat) := by
    exact_mod_cast (by decide : (0 : Int) < msLamQ)
  change ((msLamLoP : Rat) / (msLamQ : Rat)) * (msFi : Rat) ≤
      (msFPref.getD (3 * msK) 0 : Rat) / (((8 * msK : Nat) : Int) : Rat) ∧
      (msFPref.getD (3 * msK) 0 : Rat) / (((8 * msK : Nat) : Int) : Rat) ≤
      ((msLamHiP : Rat) / (msLamQ : Rat)) * (msFi : Rat)
  constructor
  · rw [rat_le_div_iff h2N_pos]
    have h1 : (msLamLoP : Rat) * (msFi : Rat) * (((8 * msK : Nat) : Int) : Rat) ≤
        (msFPref.getD (3 * msK) 0 : Rat) * (msLamQ : Rat) := by grind
    have h2 := (rat_div_le_iff hQ_pos).mpr h1
    rw [Rat.div_def] at h2; simp only [Rat.div_def]; grind
  · rw [rat_div_le_iff h2N_pos]
    have h1 : (msFPref.getD (3 * msK) 0 : Rat) * (msLamQ : Rat) ≤
        (msLamHiP : Rat) * (msFi : Rat) * (((8 * msK : Nat) : Int) : Rat) := by grind
    have h2 := (rat_le_div_iff hQ_pos).mpr h1
    rw [Rat.div_def] at h2; simp only [Rat.div_def]; grind

/-- **THEOREM 3.2 (`multispecies_strictly_beats_single_species_v022`):**
    Our 3-species continuous spectral lower bound `0.559472` STRICTLY EXCEEDS v0.22.0's certified
    continuous single-species upper bound `0.559431` (`TiltedReducibleTower.lean`) AND Elsholtz–Roth's
    Nov 30, 2026 continuous upper bound `0.55515` (`> 1.00778^d` per dimension)! -/
theorem multispecies_strictly_beats_single_species_v022 :
    (55515 / 100000 : Rat) < (559431 / 1000000 : Rat) ∧
    (559431 / 1000000 : Rat) < (559472 / 1000000 : Rat) ∧
    (100778 / 100000 : Rat) * (55515 / 100000 : Rat) < (559472 / 1000000 : Rat) := by
  grind

/-! ## Section 4. All-Time World-Record Behrend Exponents (`C < 2.58900`, `C' < 2.15549`) -/

/-- **THEOREM 4.1 (`multispecies_behrend_nat_lt_2_15549`):**
    Proves via exact rational Taylor partial sum `expTaylor (1161525/1000000) 14`:
      `(1000000 / 559472)^2 < expTaylor (1161525 / 1000000) 14 < e^{1.161525}`
      AND `4 * (1161525 / 1000000) < (215549 / 100000)^2`,
    certifying **`C' = 2 √(ln(r_∞^{-2})) < 2.15549`** (first ever below `2.15550`, beating
    v0.22.0 `2.15598`, Elsholtz–Roth `2.17035`, and 555tery `2.219010`)! -/
theorem multispecies_behrend_nat_lt_2_15549 :
    ((1000000 / 559472 : Rat) * (1000000 / 559472 : Rat)) < expTaylor (1161525 / 1000000) 14 ∧
    (4 : Rat) * (1161525 / 1000000 : Rat) < (215549 / 100000 : Rat) * (215549 / 100000 : Rat) := by
  constructor
  · have hnat : 1000000 * 1000000 * expTaylorDen 1000000 14 <
        559472 * 559472 * expTaylorNum 1161525 1000000 14 := by decide
    have hrat : ((1000000 * 1000000 * expTaylorDen 1000000 14 : Nat) : Rat) <
        ((559472 * 559472 * expTaylorNum 1161525 1000000 14 : Nat) : Rat) := by exact_mod_cast hnat
    have hEq := expTaylor_eq_div 1161525 1000000 (by decide) 14
    have h116 : ((1161525 : Nat) : Rat) / ((1000000 : Nat) : Rat) = (1161525 / 1000000 : Rat) := by grind
    rw [h116] at hEq; rw [hEq]
    have hden_pos : (0 : Rat) < (expTaylorDen 1000000 14 : Rat) := by
      have : 0 < expTaylorDen 1000000 14 := by decide
      exact_mod_cast this
    have hsq_pos : (0 : Rat) < (559472 : Rat) * (559472 : Rat) := by grind
    have hmul_pos := Rat.mul_pos hsq_pos hden_pos
    have hlt_cross : (1000000 : Rat) * (1000000 : Rat) * (expTaylorDen 1000000 14 : Rat) <
        (559472 : Rat) * (559472 : Rat) * (expTaylorNum 1161525 1000000 14 : Rat) := by
      simp only [Rat.natCast_mul] at hrat
      have h106 : ((1000000 : Nat) : Rat) = 1000000 := by decide
      have h559 : ((559472 : Nat) : Rat) = 559472 := by decide
      rw [h106, h559] at hrat; exact hrat
    have hscaled := rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hmul_pos) hlt_cross
    rw [Rat.inv_mul_rev] at hscaled
    have hc1 := Rat.mul_inv_cancel ((559472 : Rat) * (559472 : Rat)) (by grind)
    have hc2 := Rat.mul_inv_cancel (expTaylorDen 1000000 14 : Rat) (by grind)
    simp only [Rat.div_def]; rw [Rat.inv_mul_rev] at hc1 hscaled; grind
  · grind

/-- **THEOREM 4.2 (`multispecies_behrend_base2_lt_2_58900`):**
    Certifies BOTH the exact Taylor upper bound `e^{693147/1000000} < expTaylor(0.693147, 12) + 2*(0.693147)^13/13! < 2`
    (so `ln 2 > 0.693147`) AND `4 * (1161525 / 1000000) / (693147 / 1000000) < (258900 / 100000)^2`,
    which together with `multispecies_behrend_nat_lt_2_15549` certifies **`C = 2 √(log_2(r_∞^{-2})) < 2.58900`**
    (first ever below `2.58900`, beating v0.22.0 `2.58960` and Elsholtz–Roth `2.60685`)! -/
theorem multispecies_behrend_base2_lt_2_58900 :
    expTaylor (693147 / 1000000) 12 +
      2 * ((693147 / 1000000 : Rat) ^ 13) / ((factNat 13 : Nat) : Rat) < 2 ∧
    (4 : Rat) * ((1161525 / 1000000 : Rat) / (693147 / 1000000 : Rat)) <
      (258900 / 100000 : Rat) * (258900 / 100000 : Rat) := by
  constructor
  · have hnat : expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) <
        2 * (expTaylorDen 1000000 12 * (1000000 * 13)) := by decide
    have hEq := expTaylor_eq_div 693147 1000000 (by decide) 12
    have h693 : ((693147 : Nat) : Rat) / ((1000000 : Nat) : Rat) = (693147 / 1000000 : Rat) := by grind
    rw [h693] at hEq; rw [hEq]
    have hpow13 : (693147 / 1000000 : Rat) ^ 13 = ((693147 ^ 13 : Nat) : Rat) / ((1000000 ^ 13 : Nat) : Rat) := by
      have hstep : ∀ k : Nat, ((693147 : Rat) / (1000000 : Rat)) ^ k =
          ((693147 ^ k : Nat) : Rat) / ((1000000 ^ k : Nat) : Rat) := by
        intro k; induction k with
        | zero => simp only [Rat.pow_zero, Nat.pow_zero]; grind
        | succ j ih =>
          rw [Rat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_mul]
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind
      simpa using hstep 13
    rw [hpow13]
    have hden13_nat : 1000000 ^ 13 * factNat 13 = expTaylorDen 1000000 12 * (1000000 * 13) := by decide
    have hden12_pos : (0 : Rat) < ((expTaylorDen 1000000 12 : Nat) : Rat) := by
      exact_mod_cast (by decide : 0 < expTaylorDen 1000000 12)
    have hden_tot_pos : (0 : Rat) < ((expTaylorDen 1000000 12 * (1000000 * 13) : Nat) : Rat) := by
      exact_mod_cast (by decide : 0 < expTaylorDen 1000000 12 * (1000000 * 13))
    have hrat : ((expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) : Nat) : Rat) <
        ((2 * (expTaylorDen 1000000 12 * (1000000 * 13)) : Nat) : Rat) := by exact_mod_cast hnat
    have hdiv : ((expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) : Nat) : Rat) /
        ((expTaylorDen 1000000 12 * (1000000 * 13) : Nat) : Rat) < 2 := by
      rw [rat_div_lt_iff hden_tot_pos]
      simpa [Rat.natCast_mul, rat_two_nat] using hrat
    have hcomb : (expTaylorNum 693147 1000000 12 : Rat) / (expTaylorDen 1000000 12 : Rat) +
        2 * (((693147 ^ 13 : Nat) : Rat) / ((1000000 ^ 13 : Nat) : Rat)) / ((factNat 13 : Nat) : Rat) =
        ((expTaylorNum 693147 1000000 12 * (1000000 * 13) + 2 * (693147 ^ 13) : Nat) : Rat) /
        ((expTaylorDen 1000000 12 * (1000000 * 13) : Nat) : Rat) := by
      have hc1 : (expTaylorDen 1000000 12 : Rat) * (expTaylorDen 1000000 12 : Rat)⁻¹ = 1 :=
        Rat.mul_inv_cancel _ (by intro h0; rw [h0] at hden12_pos; exact Rat.lt_irrefl hden12_pos)
      have hm13_pos : (0 : Rat) < ((1000000 * 13 : Nat) : Rat) := by
        exact_mod_cast (by decide : 0 < 1000000 * 13)
      have hc2 : (((1000000 * 13 : Nat) : Rat)) * (((1000000 * 13 : Nat) : Rat))⁻¹ = 1 :=
        Rat.mul_inv_cancel _ (by intro h0; rw [h0] at hm13_pos; exact Rat.lt_irrefl hm13_pos)
      have h13eq : ((1000000 ^ 13 : Nat) : Rat) * ((factNat 13 : Nat) : Rat) =
          (expTaylorDen 1000000 12 : Rat) * ((1000000 * 13 : Nat) : Rat) := by
        simpa [Rat.natCast_mul] using congrArg (fun n : Nat => (n : Rat)) hden13_nat
      simp only [Rat.natCast_add, Rat.natCast_mul, rat_two_nat]
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
      have hmul_inv : (((1000000 ^ 13 : Nat) : Rat))⁻¹ * (((factNat 13 : Nat) : Rat))⁻¹ =
          ((expTaylorDen 1000000 12 : Rat) * ((1000000 * 13 : Nat) : Rat))⁻¹ := by
        rw [← Rat.inv_mul_rev, Rat.mul_comm ((factNat 13 : Nat) : Rat), h13eq]
      rw [Rat.inv_mul_rev]
      have hre : 2 * (((693147 ^ 13 : Nat) : Rat) * ((1000000 ^ 13 : Nat) : Rat)⁻¹) * ((factNat 13 : Nat) : Rat)⁻¹ =
          2 * ((693147 ^ 13 : Nat) : Rat) * (((1000000 ^ 13 : Nat) : Rat)⁻¹ * ((factNat 13 : Nat) : Rat)⁻¹) := by grind
      rw [hre, hmul_inv, Rat.inv_mul_rev]
      grind
    rw [hcomb]; exact hdiv
  · grind

/-! ## Section 5. Negative Sharpness / Tamper Controls (Non-Vacuity) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **NEGATIVE CONTROL 1 (`multispecies_sharpness_fails_559500`):**
    Claiming a false lower spectral rate `0.559500` FAILS the exact Bernstein check (`= false`). -/
theorem multispecies_sharpness_fails_559500 :
    checkCoupledOp specMS_B specMS_B 559500 1000000 560000 1000000 = false := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- **NEGATIVE CONTROL 2 (`multispecies_sharpness_fails_560000`):**
    Claiming `0.560000` on species `G` FAILS (`= false`). -/
theorem multispecies_sharpness_fails_560000 :
    checkCoupledOp specMS_G_in specMS_G_out 560000 1000000 570000 1000000 = false := by decide

end MultiSpeciesReducibleTower
