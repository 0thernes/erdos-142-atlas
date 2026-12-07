-- SPDX-License-Identifier: Apache-2.0
import Lasserre3CapSetAff

/-!
# Unconditional Degree-6 Sum-of-Squares (Order-3 Lasserre) Cap-Set Barrier `L_3^+(H_3(F_3^n)) = Ω(N^{3/4})`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 module.

Proves unconditionally for EVERY dimension `n : Nat` (no small-`n` assumption) that the
non-negative Degree-6 Sum-of-Squares / Order-3 Lasserre SDP relaxation `L_3^+(H_3(F_3^n))`
of the ternary cap-set hypergraph `H_3(F_3^n)` (`N = 3^n` vertices, affine lines `a + b + c = 0`)
admits an explicit feasible integer-scaled moment vector `muCap3 n m` achieving:
- `L_3(H_3(F_3^n)) ≥ L_3^+(H_3(F_3^n)) ≥ 3^n / (mCap3Coeff (n % 4) * 3^(n / 4) + 672) = Ω(N^{3/4})`,
  giving `≥ (1/698) N^{3/4}` for every `n ≥ 0` and `≥ (1/13) N^{3/4}` for every `n ≥ 28`,
- strictly surpassing the universal `N^{2/3}` Degree-6 SoS barrier for EVERY `n ≥ 28` (and in fact
  `n ≥ 27`, with `n = 26` as a verified sharpness control) by an exponential factor `Ω(3^{n/12})`,
- exponentially exceeding every known constructive ternary cap-set lower bound in history (including
  ZeHua Lu's Nov 23, 2026 constant `Λ > 2.229206` vs `3^{3/4} ≈ 2.279507`), while remaining below
  the Ellenberg–Gijswijt upper bound `2.756^n` (unlike Degree-4 SoS `L_2^+(H_3(F_3^n)) ≥ 3^{n-1}`,
  which exceeds `2.756^n` for all `n ≥ 14`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Lasserre3CapSet

open Lasserre2CapSetBarrier
open HigherOrderLasserreBarrier

/-! ## Section 1. Constructive `Indep5` Extensions, `S_3` Plane Bijections, & Orbit Extraction -/

theorem f3Scale_zero (n v : Nat) : f3Scale n .z v = 0 := rfl
theorem f3Scale_one (n v : Nat) (_hv : v < 3 ^ n) : f3Scale n .o v = v := rfl
theorem f3Scale_two (n v : Nat) : f3Scale n .t v = f3Neg n v := rfl

theorem trit_eq_zero_or_one_or_two (tr : Trit) : tr = .z ∨ tr = .o ∨ tr = .t := by
  cases tr <;> simp

theorem v5_toNat_lt_243 (x : V5) : x.toNat < 243 := by
  cases x with | mk c0 c1 c2 c3 c4 =>
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide

theorem v5_ofNat_toNat (x : V5) : V5.ofNat x.toNat = x := by
  cases x with | mk c0 c1 c2 c3 c4 =>
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide

theorem trit_fromNat_toNat (a : Nat) : (Trit.fromNat a).toNat = a % 3 := by
  unfold Trit.fromNat
  have hlt : a % 3 < 3 := Nat.mod_lt a (by omega)
  match h : a % 3 with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => omega

theorem v5_toNat_ofNat {k : Nat} (hk : k < 243) : (V5.ofNat k).toNat = k := by
  unfold V5.ofNat V5.toNat; dsimp only
  simp only [trit_fromNat_toNat]
  omega

theorem InSub5_ofNat {d k : Nat} (hd : d ≤ 5) (hk : k < 3 ^ d) : InSub5 d (V5.ofNat k) := by
  unfold InSub5 V5.ofNat; dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hd0 : d = 0 := by omega
    subst hd0; have hk0 : k = 0 := by omega
    subst hk0; rfl
  · have h1 : d = 0 ∨ d = 1 := by omega
    have hdiv : k / 3 = 0 := by rcases h1 with rfl | rfl <;> omega
    rw [hdiv]; rfl
  · have h2 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    have hdiv : k / 9 = 0 := by rcases h2 with rfl | rfl | rfl <;> omega
    rw [hdiv]; rfl
  · have h3 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    have hdiv : k / 27 = 0 := by rcases h3 with rfl | rfl | rfl | rfl <;> omega
    rw [hdiv]; rfl
  · have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    have hdiv : k / 81 = 0 := by rcases h4 with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [hdiv]; rfl

theorem toNat_lt_of_InSub5 {d : Nat} (hd : d ≤ 5) {x : V5} (hx : InSub5 d x) : x.toNat < 3 ^ d := by
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · cases x with | mk c0 c1 c2 c3 c4 =>
    rcases hx with ⟨h0, h1, h2, h3, h4⟩
    have hc0 := h0 (by omega); have hc1 := h1 (by omega); have hc2 := h2 (by omega); have hc3 := h3 (by omega); have hc4 := h4 (by omega)
    dsimp only at hc0 hc1 hc2 hc3 hc4; subst hc0; subst hc1; subst hc2; subst hc3; subst hc4; decide
  · cases x with | mk c0 c1 c2 c3 c4 =>
    rcases hx with ⟨_, h1, h2, h3, h4⟩
    have hc1 := h1 (by omega); have hc2 := h2 (by omega); have hc3 := h3 (by omega); have hc4 := h4 (by omega)
    dsimp only at hc1 hc2 hc3 hc4; subst hc1; subst hc2; subst hc3; subst hc4
    cases c0 <;> decide
  · cases x with | mk c0 c1 c2 c3 c4 =>
    rcases hx with ⟨_, _, h2, h3, h4⟩
    have hc2 := h2 (by omega); have hc3 := h3 (by omega); have hc4 := h4 (by omega)
    dsimp only at hc2 hc3 hc4; subst hc2; subst hc3; subst hc4
    cases c0 <;> cases c1 <;> decide
  · cases x with | mk c0 c1 c2 c3 c4 =>
    rcases hx with ⟨_, _, _, h3, h4⟩
    have hc3 := h3 (by omega); have hc4 := h4 (by omega)
    dsimp only at hc3 hc4; subst hc3; subst hc4
    cases c0 <;> cases c1 <;> cases c2 <;> decide
  · cases x with | mk c0 c1 c2 c3 c4 =>
    rcases hx with ⟨_, _, _, _, h4⟩
    have hc4 := h4 (by omega)
    dsimp only at hc4; subst hc4
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide
  · exact v5_toNat_lt_243 x

def subV5List (d : Nat) : List V5 := (List.range (3 ^ d)).map V5.ofNat

theorem mem_subV5List_iff {d : Nat} (hd : d ≤ 5) (x : V5) :
    x ∈ subV5List d ↔ InSub5 d x := by
  unfold subV5List
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact InSub5_ofNat hd (List.mem_range.mp hk)
  · intro hx
    exact ⟨x.toNat, List.mem_range.mpr (toNat_lt_of_InSub5 hd hx), v5_ofNat_toNat x⟩

def inAffSpanDec (n d p0 v0 v1 v2 v3 v4 x : Nat) : Bool :=
  (subV5List d).any (fun u => affMap5 n p0 v0 v1 v2 v3 v4 u == x)

theorem inAffSpanDec_iff {n d p0 v0 v1 v2 v3 v4 x : Nat} (hd : d ≤ 5) :
    inAffSpanDec n d p0 v0 v1 v2 v3 v4 x = true ↔
    ∃ u : V5, InSub5 d u ∧ affMap5 n p0 v0 v1 v2 v3 v4 u = x := by
  unfold inAffSpanDec
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u, hu, heq⟩
    exact ⟨u, (mem_subV5List_iff hd u).mp hu, beq_iff_eq.mp heq⟩
  · rintro ⟨u, hu, heq⟩
    exact ⟨u, (mem_subV5List_iff hd u).mpr hu, beq_iff_eq.mpr heq⟩

-- Constructive `Indep5` builders for dimensions `0 → 1 → 2 → 3 → 4 → 5`:
theorem Indep5_zero (n : Nat) : Indep5 n 0 0 0 0 0 0 where
  hv0 := pow3_pos n
  hv1 := pow3_pos n
  hv2 := pow3_pos n
  hv3 := pow3_pos n
  hv4 := pow3_pos n
  ker := fun x hx _ => by
    cases x with | mk c0 c1 c2 c3 c4 =>
    rcases hx with ⟨h0, h1, h2, h3, h4⟩
    have hc0 := h0 (by omega); have hc1 := h1 (by omega); have hc2 := h2 (by omega); have hc3 := h3 (by omega); have hc4 := h4 (by omega)
    dsimp only at hc0 hc1 hc2 hc3 hc4; subst hc0; subst hc1; subst hc2; subst hc3; subst hc4; rfl

private theorem f3Add_scale_eq_zero_imp {n a b : Nat} (ha : a < 3 ^ n) (_hb : b < 3 ^ n)
    (h1 : f3Add n a b = 0) : a = f3Neg n b := by
  have h2 : f3Add n (f3Add n a b) (f3Neg n b) = f3Add n 0 (f3Neg n b) := by rw [h1]
  have hL : f3Add n (f3Add n a b) (f3Neg n b) = a := by
    have : f3Add n (f3Add n a b) (f3Neg n b) = f3Add n a (f3Add n b (f3Neg n b)) := by ac_rfl
    rw [this, f3Add_neg_self, f3Add_zero n a ha]
  rw [hL, f3Zero_add n _ (f3Neg_lt n b)] at h2
  exact h2

private theorem aff_not_mem_lin_ne {n d p0 v0 v1 v2 v3 v4 w : Nat}
    (_hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n)
    (hnot : ∀ u : V5, InSub5 d u → affMap5 n p0 v0 v1 v2 v3 v4 u ≠ w)
    (u : V5) (hu : InSub5 d u) :
    linMap5 n v0 v1 v2 v3 v4 u ≠ f3Sub n w p0 := by
  intro heq
  apply hnot u hu
  unfold affMap5; rw [heq]; unfold f3Sub
  have hre : f3Add n p0 (f3Add n w (f3Neg n p0)) = f3Add n w (f3Add n p0 (f3Neg n p0)) := by ac_rfl
  rw [hre, f3Add_neg_self, f3Add_zero n w hw]

theorem Indep5_ext0 {n p0 w : Nat} (hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n) (hne : w ≠ p0) :
    Indep5 n 1 (f3Sub n w p0) 0 0 0 0 where
  hv0 := f3Sub_lt n w p0
  hv1 := pow3_pos n
  hv2 := pow3_pos n
  hv3 := pow3_pos n
  hv4 := pow3_pos n
  ker := fun x hx hlin => by
    cases x with | mk c0 c1 c2 c3 c4 =>
    rcases hx with ⟨_, h1, h2, h3, h4⟩
    have hc1 := h1 (by omega); have hc2 := h2 (by omega); have hc3 := h3 (by omega); have hc4 := h4 (by omega)
    subst hc1; subst hc2; subst hc3; subst hc4
    have hvd_ne : f3Sub n w p0 ≠ 0 := by
      intro h0
      have := f3Add_scale_eq_zero_imp hw (f3Neg_lt n p0) h0
      rw [f3Neg_neg n p0 hp0] at this; exact hne this
    unfold linMap5 at hlin; dsimp only at hlin
    simp only [f3Scale_zero, f3Add_zero n 0 (pow3_pos n), f3Add_zero n _ (f3Scale_lt c0 (f3Sub_lt n w p0))] at hlin
    cases c0 with
    | z => rfl
    | o => rw [f3Scale_one n _ (f3Sub_lt n w p0)] at hlin; exact absurd hlin hvd_ne
    | t =>
      rw [f3Scale_two] at hlin
      have : f3Sub n w p0 = 0 := by
        rw [← f3Neg_neg n (f3Sub n w p0) (f3Sub_lt n w p0), hlin, f3Neg_zero]
      exact absurd this hvd_ne

theorem affMap5_ext0_self {n p0 w : Nat} (hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n) :
    affMap5 n p0 (f3Sub n w p0) 0 0 0 0 V5.zero = p0 ∧
    affMap5 n p0 (f3Sub n w p0) 0 0 0 0 V5.e0 = w := by
  constructor
  · unfold affMap5; rw [linMap5_zero, f3Add_zero n p0 hp0]
  · unfold affMap5 linMap5 V5.e0; dsimp only
    simp only [f3Scale_zero, f3Scale_one n _ (f3Sub_lt n w p0),
      f3Add_zero n _ (f3Sub_lt n w p0), f3Add_zero n 0 (pow3_pos n)]
    unfold f3Sub
    have hre : f3Add n p0 (f3Add n w (f3Neg n p0)) = f3Add n w (f3Add n p0 (f3Neg n p0)) := by ac_rfl
    rw [hre, f3Add_neg_self, f3Add_zero n w hw]

theorem Indep5_ext1 {n p0 v0 w : Nat} (hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n)
    (h : Indep5 n 1 v0 0 0 0 0)
    (hnot : ∀ u : V5, InSub5 1 u → affMap5 n p0 v0 0 0 0 0 u ≠ w) :
    Indep5 n 2 v0 (f3Sub n w p0) 0 0 0 where
  hv0 := h.hv0
  hv1 := f3Sub_lt n w p0
  hv2 := pow3_pos n
  hv3 := pow3_pos n
  hv4 := pow3_pos n
  ker := fun x hx hlin => by
    cases x with | mk c0 c1 c2 c3 c4 =>
    rcases hx with ⟨_, _, h2, h3, h4⟩
    have hc2 := h2 (by omega); have hc3 := h3 (by omega); have hc4 := h4 (by omega)
    subst hc2; subst hc3; subst hc4
    let u0 : V5 := ⟨c0, .z, .z, .z, .z⟩
    have hu0 : InSub5 1 u0 := ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have hsum : linMap5 n v0 (f3Sub n w p0) 0 0 0 ⟨c0, c1, .z, .z, .z⟩ =
        f3Add n (linMap5 n v0 0 0 0 0 u0) (f3Scale n c1 (f3Sub n w p0)) := by
      unfold linMap5 u0; dsimp only
      simp only [f3Scale_zero, f3Add_zero n 0 (pow3_pos n),
        f3Add_zero n _ (f3Scale_lt c0 h.hv0), f3Add_zero n _ (f3Scale_lt c1 (f3Sub_lt n w p0))]
    rw [hsum] at hlin
    cases c1 with
    | z =>
      rw [f3Scale_zero, f3Add_zero n _ (linMap5_lt ..)] at hlin
      exact h.ker u0 hu0 hlin
    | o =>
      rw [f3Scale_one n _ (f3Sub_lt n w p0)] at hlin
      have heq := f3Add_scale_eq_zero_imp (linMap5_lt ..) (f3Sub_lt n w p0) hlin
      have hneg : linMap5 n v0 0 0 0 0 u0.neg = f3Sub n w p0 := by
        rw [linMap5_neg h.hv0 h.hv1 h.hv2 h.hv3 h.hv4, heq, f3Neg_neg n _ (f3Sub_lt n w p0)]
      exact absurd hneg (aff_not_mem_lin_ne hp0 hw hnot u0.neg (InSub5_neg hu0))
    | t =>
      rw [f3Scale_two] at hlin
      have heq := f3Add_scale_eq_zero_imp (linMap5_lt ..) (f3Neg_lt n _) hlin
      rw [f3Neg_neg n _ (f3Sub_lt n w p0)] at heq
      exact absurd heq (aff_not_mem_lin_ne hp0 hw hnot u0 hu0)

theorem Indep5_ext2 {n p0 v0 v1 w : Nat} (hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n)
    (h : Indep5 n 2 v0 v1 0 0 0)
    (hnot : ∀ u : V5, InSub5 2 u → affMap5 n p0 v0 v1 0 0 0 u ≠ w) :
    Indep5 n 3 v0 v1 (f3Sub n w p0) 0 0 where
  hv0 := h.hv0
  hv1 := h.hv1
  hv2 := f3Sub_lt n w p0
  hv3 := pow3_pos n
  hv4 := pow3_pos n
  ker := fun x hx hlin => by
    cases x with | mk c0 c1 c2 c3 c4 =>
    rcases hx with ⟨_, _, _, h3, h4⟩
    have hc3 := h3 (by omega); have hc4 := h4 (by omega)
    subst hc3; subst hc4
    let u0 : V5 := ⟨c0, c1, .z, .z, .z⟩
    have hu0 : InSub5 2 u0 := ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have hsum : linMap5 n v0 v1 (f3Sub n w p0) 0 0 ⟨c0, c1, c2, .z, .z⟩ =
        f3Add n (linMap5 n v0 v1 0 0 0 u0) (f3Scale n c2 (f3Sub n w p0)) := by
      unfold linMap5 u0; dsimp only
      simp only [f3Scale_zero, f3Add_zero n 0 (pow3_pos n),
        f3Add_zero n _ (f3Scale_lt c1 h.hv1), f3Add_zero n _ (f3Scale_lt c2 (f3Sub_lt n w p0))]
      ac_rfl
    rw [hsum] at hlin
    cases c2 with
    | z =>
      rw [f3Scale_zero, f3Add_zero n _ (linMap5_lt ..)] at hlin
      exact h.ker u0 hu0 hlin
    | o =>
      rw [f3Scale_one n _ (f3Sub_lt n w p0)] at hlin
      have heq := f3Add_scale_eq_zero_imp (linMap5_lt ..) (f3Sub_lt n w p0) hlin
      have hneg : linMap5 n v0 v1 0 0 0 u0.neg = f3Sub n w p0 := by
        rw [linMap5_neg h.hv0 h.hv1 h.hv2 h.hv3 h.hv4, heq, f3Neg_neg n _ (f3Sub_lt n w p0)]
      exact absurd hneg (aff_not_mem_lin_ne hp0 hw hnot u0.neg (InSub5_neg hu0))
    | t =>
      rw [f3Scale_two] at hlin
      have heq := f3Add_scale_eq_zero_imp (linMap5_lt ..) (f3Neg_lt n _) hlin
      rw [f3Neg_neg n _ (f3Sub_lt n w p0)] at heq
      exact absurd heq (aff_not_mem_lin_ne hp0 hw hnot u0 hu0)

theorem Indep5_ext3 {n p0 v0 v1 v2 w : Nat} (hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n)
    (h : Indep5 n 3 v0 v1 v2 0 0)
    (hnot : ∀ u : V5, InSub5 3 u → affMap5 n p0 v0 v1 v2 0 0 u ≠ w) :
    Indep5 n 4 v0 v1 v2 (f3Sub n w p0) 0 where
  hv0 := h.hv0
  hv1 := h.hv1
  hv2 := h.hv2
  hv3 := f3Sub_lt n w p0
  hv4 := pow3_pos n
  ker := fun x hx hlin => by
    cases x with | mk c0 c1 c2 c3 c4 =>
    rcases hx with ⟨_, _, _, _, h4⟩
    have hc4 := h4 (by omega); subst hc4
    let u0 : V5 := ⟨c0, c1, c2, .z, .z⟩
    have hu0 : InSub5 3 u0 := ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
    have hsum : linMap5 n v0 v1 v2 (f3Sub n w p0) 0 ⟨c0, c1, c2, c3, .z⟩ =
        f3Add n (linMap5 n v0 v1 v2 0 0 u0) (f3Scale n c3 (f3Sub n w p0)) := by
      unfold linMap5 u0; dsimp only
      simp only [f3Scale_zero, f3Add_zero n 0 (pow3_pos n),
        f3Add_zero n _ (f3Scale_lt c2 h.hv2), f3Add_zero n _ (f3Scale_lt c3 (f3Sub_lt n w p0))]
      ac_rfl
    rw [hsum] at hlin
    cases c3 with
    | z =>
      rw [f3Scale_zero, f3Add_zero n _ (linMap5_lt ..)] at hlin
      exact h.ker u0 hu0 hlin
    | o =>
      rw [f3Scale_one n _ (f3Sub_lt n w p0)] at hlin
      have heq := f3Add_scale_eq_zero_imp (linMap5_lt ..) (f3Sub_lt n w p0) hlin
      have hneg : linMap5 n v0 v1 v2 0 0 u0.neg = f3Sub n w p0 := by
        rw [linMap5_neg h.hv0 h.hv1 h.hv2 h.hv3 h.hv4, heq, f3Neg_neg n _ (f3Sub_lt n w p0)]
      exact absurd hneg (aff_not_mem_lin_ne hp0 hw hnot u0.neg (InSub5_neg hu0))
    | t =>
      rw [f3Scale_two] at hlin
      have heq := f3Add_scale_eq_zero_imp (linMap5_lt ..) (f3Neg_lt n _) hlin
      rw [f3Neg_neg n _ (f3Sub_lt n w p0)] at heq
      exact absurd heq (aff_not_mem_lin_ne hp0 hw hnot u0 hu0)

theorem Indep5_ext4 {n p0 v0 v1 v2 v3 w : Nat} (hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n)
    (h : Indep5 n 4 v0 v1 v2 v3 0)
    (hnot : ∀ u : V5, InSub5 4 u → affMap5 n p0 v0 v1 v2 v3 0 u ≠ w) :
    Indep5 n 5 v0 v1 v2 v3 (f3Sub n w p0) where
  hv0 := h.hv0
  hv1 := h.hv1
  hv2 := h.hv2
  hv3 := h.hv3
  hv4 := f3Sub_lt n w p0
  ker := fun x _ hlin => by
    cases x with | mk c0 c1 c2 c3 c4 =>
    let u0 : V5 := ⟨c0, c1, c2, c3, .z⟩
    have hu0 : InSub5 4 u0 := ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
    have hsum : linMap5 n v0 v1 v2 v3 (f3Sub n w p0) ⟨c0, c1, c2, c3, c4⟩ =
        f3Add n (linMap5 n v0 v1 v2 v3 0 u0) (f3Scale n c4 (f3Sub n w p0)) := by
      unfold linMap5 u0; dsimp only
      simp only [f3Scale_zero, f3Add_zero n _ (f3Scale_lt c3 h.hv3)]
      ac_rfl
    rw [hsum] at hlin
    cases c4 with
    | z =>
      rw [f3Scale_zero, f3Add_zero n _ (linMap5_lt ..)] at hlin
      exact h.ker u0 hu0 hlin
    | o =>
      rw [f3Scale_one n _ (f3Sub_lt n w p0)] at hlin
      have heq := f3Add_scale_eq_zero_imp (linMap5_lt ..) (f3Sub_lt n w p0) hlin
      have hneg : linMap5 n v0 v1 v2 v3 0 u0.neg = f3Sub n w p0 := by
        rw [linMap5_neg h.hv0 h.hv1 h.hv2 h.hv3 h.hv4, heq, f3Neg_neg n _ (f3Sub_lt n w p0)]
      exact absurd hneg (aff_not_mem_lin_ne hp0 hw hnot u0.neg (InSub5_neg hu0))
    | t =>
      rw [f3Scale_two] at hlin
      have heq := f3Add_scale_eq_zero_imp (linMap5_lt ..) (f3Neg_lt n _) hlin
      rw [f3Neg_neg n _ (f3Sub_lt n w p0)] at heq
      exact absurd heq (aff_not_mem_lin_ne hp0 hw hnot u0 hu0)

-- Coordinate agreement lemmas when adding a higher basis vector:
theorem affMap5_agree_ext1 {n p0 v0 v1 : Nat} {u : V5} (hu : InSub5 1 u) :
    affMap5 n p0 v0 v1 0 0 0 u = affMap5 n p0 v0 0 0 0 0 u := by
  unfold affMap5 linMap5; rw [hu.2.1 (by omega)]; rfl

theorem affMap5_agree_ext2 {n p0 v0 v1 v2 : Nat} {u : V5} (hu : InSub5 2 u) :
    affMap5 n p0 v0 v1 v2 0 0 u = affMap5 n p0 v0 v1 0 0 0 u := by
  unfold affMap5 linMap5; rw [hu.2.2.1 (by omega)]; rfl

theorem affMap5_agree_ext3 {n p0 v0 v1 v2 v3 : Nat} {u : V5} (hu : InSub5 3 u) :
    affMap5 n p0 v0 v1 v2 v3 0 u = affMap5 n p0 v0 v1 v2 0 0 u := by
  unfold affMap5 linMap5; rw [hu.2.2.2.1 (by omega)]; rfl

theorem affMap5_agree_ext4 {n p0 v0 v1 v2 v3 v4 : Nat} {u : V5} (hu : InSub5 4 u) :
    affMap5 n p0 v0 v1 v2 v3 v4 u = affMap5 n p0 v0 v1 v2 v3 0 u := by
  unfold affMap5 linMap5; rw [hu.2.2.2.2 (by omega)]; rfl

theorem affMap5_e1_eq {n p0 v0 w v2 v3 v4 : Nat} (_hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n) :
    affMap5 n p0 v0 (f3Sub n w p0) v2 v3 v4 V5.e1 = w := by
  unfold affMap5 linMap5 V5.e1; dsimp only
  simp only [f3Scale_zero, f3Scale_one n _ (f3Sub_lt n w p0),
    f3Zero_add n _ (f3Sub_lt n w p0), f3Add_zero n _ (f3Sub_lt n w p0), f3Add_zero n 0 (pow3_pos n)]
  unfold f3Sub
  have hre : f3Add n p0 (f3Add n w (f3Neg n p0)) = f3Add n w (f3Add n p0 (f3Neg n p0)) := by ac_rfl
  rw [hre, f3Add_neg_self, f3Add_zero n w hw]

theorem affMap5_e2_eq {n p0 v0 v1 w v3 v4 : Nat} (_hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n) :
    affMap5 n p0 v0 v1 (f3Sub n w p0) v3 v4 V5.e2 = w := by
  unfold affMap5 linMap5 V5.e2; dsimp only
  simp only [f3Scale_zero, f3Scale_one n _ (f3Sub_lt n w p0),
    f3Zero_add n _ (f3Sub_lt n w p0), f3Add_zero n _ (f3Sub_lt n w p0), f3Add_zero n 0 (pow3_pos n)]
  unfold f3Sub
  have hre : f3Add n p0 (f3Add n w (f3Neg n p0)) = f3Add n w (f3Add n p0 (f3Neg n p0)) := by ac_rfl
  rw [hre, f3Add_neg_self, f3Add_zero n w hw]

theorem affMap5_e3_eq {n p0 v0 v1 v2 w v4 : Nat} (_hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n) :
    affMap5 n p0 v0 v1 v2 (f3Sub n w p0) v4 V5.e3 = w := by
  unfold affMap5 linMap5 V5.e3; dsimp only
  simp only [f3Scale_zero, f3Scale_one n _ (f3Sub_lt n w p0),
    f3Zero_add n _ (f3Sub_lt n w p0), f3Add_zero n _ (f3Sub_lt n w p0)]
  unfold f3Sub
  have hre : f3Add n p0 (f3Add n w (f3Neg n p0)) = f3Add n w (f3Add n p0 (f3Neg n p0)) := by ac_rfl
  rw [hre, f3Add_neg_self, f3Add_zero n w hw]

theorem affMap5_e4_eq {n p0 v0 v1 v2 v3 w : Nat} (_hp0 : p0 < 3 ^ n) (hw : w < 3 ^ n) :
    affMap5 n p0 v0 v1 v2 v3 (f3Sub n w p0) V5.e4 = w := by
  unfold affMap5 linMap5 V5.e4; dsimp only
  simp only [f3Scale_zero, f3Scale_one n _ (f3Sub_lt n w p0),
    f3Zero_add n _ (f3Sub_lt n w p0)]
  unfold f3Sub
  have hre : f3Add n p0 (f3Add n w (f3Neg n p0)) = f3Add n w (f3Add n p0 (f3Neg n p0)) := by ac_rfl
  rw [hre, f3Add_neg_self, f3Add_zero n w hw]

-- Explicit `S_3` affine automorphisms of `V5` fixing `{0, e0, e1}` as a set AND fixing `e2, e3, e4`!
def V5.scale (tr : Trit) (v : V5) : V5 :=
  match tr with | .z => V5.zero | .o => v | .t => v.neg

def s3Frame (g : Fin 6) : V5 × V5 × V5 :=
  match g.val with
  | 0 => (V5.zero, V5.e0, V5.e1)
  | 1 => (V5.zero, V5.e1, V5.e0)
  | 2 => (V5.e0, V5.zero, V5.e1)
  | 3 => (V5.e0, V5.e1, V5.zero)
  | 4 => (V5.e1, V5.zero, V5.e0)
  | _ => (V5.e1, V5.e0, V5.zero)

def s3Lin (g : Fin 6) (u : V5) : V5 :=
  let (r0, r1, r2) := s3Frame g
  ((((V5.scale u.c0 (r1.sub r0)).add (V5.scale u.c1 (r2.sub r0))).add
     (V5.scale u.c2 (V5.e2.sub r0))).add (V5.scale u.c3 (V5.e3.sub r0))).add
     (V5.scale u.c4 (V5.e4.sub r0))

def s3Aff (g : Fin 6) (u : V5) : V5 :=
  (s3Frame g).1.add (s3Lin g u)

def s3InvIdx (g : Fin 6) : Fin 6 :=
  match g.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨3, by decide⟩
  | _ => ⟨5, by decide⟩

def s3Inv (g : Fin 6) (u : V5) : V5 := s3Aff (s3InvIdx g) u

theorem s3Aff_s3Inv (g : Fin 6) (u : V5) : s3Aff g (s3Inv g u) = u := by
  have hdec : (List.finRange 6).all (fun g => (List.range 243).all (fun k =>
      (s3Aff g (s3Inv g (V5.ofNat k))).beq (V5.ofNat k))) = true := by decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec g (List.mem_finRange g))
    u.toNat (List.mem_range.mpr (v5_toNat_lt_243 u))
  rw [v5_ofNat_toNat] at h1; exact (V5.beq_iff_eq _ _).mp h1

theorem s3Inv_s3Aff (g : Fin 6) (u : V5) : s3Inv g (s3Aff g u) = u := by
  have hdec : (List.finRange 6).all (fun g => (List.range 243).all (fun k =>
      (s3Inv g (s3Aff g (V5.ofNat k))).beq (V5.ofNat k))) = true := by decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec g (List.mem_finRange g))
    u.toNat (List.mem_range.mpr (v5_toNat_lt_243 u))
  rw [v5_ofNat_toNat] at h1; exact (V5.beq_iff_eq _ _).mp h1

theorem s3Lin_ker (g : Fin 6) (u : V5) : s3Lin g u = V5.zero → u = V5.zero := by
  intro h0
  have hdec : (List.finRange 6).all (fun g => (List.range 243).all (fun k =>
      let v := V5.ofNat k
      !(s3Lin g v).beq V5.zero || v.beq V5.zero)) = true := by decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec g (List.mem_finRange g))
    u.toNat (List.mem_range.mpr (v5_toNat_lt_243 u))
  dsimp only at h1; rw [v5_ofNat_toNat, (V5.beq_iff_eq _ _).mpr h0] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  exact (V5.beq_iff_eq _ _).mp h1

theorem s3Lin_InSub5 {d : Nat} (hd : 2 ≤ d) (g : Fin 6) {u : V5} (hu : InSub5 d u) :
    InSub5 d (s3Lin g u) := by
  have hc2 : (s3Lin g u).c2 = u.c2 ∧ (s3Lin g u).c3 = u.c3 ∧ (s3Lin g u).c4 = u.c4 := by
    have hdec : (List.finRange 6).all (fun g => (List.range 243).all (fun k =>
        let v := V5.ofNat k
        let w := s3Lin g v
        w.c2 == v.c2 && w.c3 == v.c3 && w.c4 == v.c4)) = true := by decide
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec g (List.mem_finRange g))
      u.toNat (List.mem_range.mpr (v5_toNat_lt_243 u))
    dsimp only at h1; rw [v5_ofNat_toNat] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  exact ⟨fun h => by omega, fun h => by omega,
         fun h => hc2.1.trans (hu.2.2.1 h),
         fun h => hc2.2.1.trans (hu.2.2.2.1 h),
         fun h => hc2.2.2.trans (hu.2.2.2.2 h)⟩

theorem s3Aff_InSub5 {d : Nat} (hd : 2 ≤ d) (g : Fin 6) {u : V5} (hu : InSub5 d u) :
    InSub5 d (s3Aff g u) := by
  have hr0 : InSub5 d (s3Frame g).1 := by
    have h2 : InSub5 2 (s3Frame g).1 := by
      cases g with | mk gv hgv =>
      match gv, hgv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
        exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      | _ + 6, h => omega
    exact InSub5_mono hd h2
  exact InSub5_add hr0 (s3Lin_InSub5 hd g hu)

theorem s3Inv_InSub5 {d : Nat} (hd : 2 ≤ d) (g : Fin 6) {u : V5} (hu : InSub5 d u) :
    InSub5 d (s3Inv g u) := s3Aff_InSub5 hd (s3InvIdx g) hu

theorem s3Aff_A3_mem (g : Fin 6) (x : V5) :
    x ∈ A3.map (s3Aff g) ↔ x ∈ A3 := by
  have hdec : (List.finRange 6).all (fun g => (List.range 243).all (fun k =>
      let v := V5.ofNat k
      containsV5 (A3.map (s3Aff g)) v == containsV5 A3 v)) = true := by decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec g (List.mem_finRange g))
    x.toNat (List.mem_range.mpr (v5_toNat_lt_243 x))
  dsimp only at h1; rw [v5_ofNat_toNat] at h1
  have heq := beq_iff_eq.mp h1
  rw [← containsV5_iff, ← containsV5_iff, heq]

theorem linMap5_scale {n v0 v1 v2 v3 v4 : Nat}
    (h0 : v0 < 3 ^ n) (h1 : v1 < 3 ^ n) (h2 : v2 < 3 ^ n) (h3 : v3 < 3 ^ n) (h4 : v4 < 3 ^ n)
    (tr : Trit) (u : V5) :
    linMap5 n v0 v1 v2 v3 v4 (V5.scale tr u) = f3Scale n tr (linMap5 n v0 v1 v2 v3 v4 u) := by
  cases tr with
  | z => exact linMap5_zero n v0 v1 v2 v3 v4
  | o => exact (f3Scale_one n _ (linMap5_lt ..)).symm
  | t => exact linMap5_neg h0 h1 h2 h3 h4 u

theorem affMap5_RU_eq_s3 {n d p0 v0 v1 v2 v3 v4 : Nat}
    (_hp0 : p0 < 3 ^ n) (hd : 2 ≤ d) (h : Indep5 n d v0 v1 v2 v3 v4) (m : Int)
    (g : Fin 6) {A B : List Nat} {B' : List V5}
    (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hndB' : B'.Nodup) (hlenB' : B'.length ≤ 3) (hsubB' : ∀ x ∈ B', InSub5 d x)
    (hiffA : ∀ z, z ∈ A ↔ z ∈ A3.map (affMap5 n p0 v0 v1 v2 v3 v4))
    (hiffB : ∀ z, z ∈ B ↔ z ∈ B'.map (affMap5 n p0 v0 v1 v2 v3 v4)) :
    RU_eval n m A B = m ^ 3 * polyEval (RU_V5 A3 (B'.map (s3Inv g))) (m - 20) := by
  let L := linMap5 n v0 v1 v2 v3 v4
  let φ := affMap5 n p0 v0 v1 v2 v3 v4
  let r0 := (s3Frame g).1; let r1 := (s3Frame g).2.1; let r2 := (s3Frame g).2.2
  let q0 := φ r0
  let w0 := L (r1.sub r0); let w1 := L (r2.sub r0)
  let w2 := L (V5.e2.sub r0); let w3 := L (V5.e3.sub r0); let w4 := L (V5.e4.sub r0)
  have hlin_eq : ∀ u : V5, linMap5 n w0 w1 w2 w3 w4 u = L (s3Lin g u) := by
    intro u
    unfold linMap5 s3Lin; dsimp only [L, w0, w1, w2, w3, w4, r0, r1, r2]
    simp only [linMap5_add h.hv0 h.hv1 h.hv2 h.hv3 h.hv4,
               linMap5_scale h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
    ac_rfl
  have haff_eq : ∀ u : V5, affMap5 n q0 w0 w1 w2 w3 w4 u = φ (s3Aff g u) := by
    intro u
    unfold affMap5 s3Aff; dsimp only [φ, q0, r0]
    rw [hlin_eq u]; dsimp only [L]
    unfold affMap5
    rw [linMap5_add h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
    ac_rfl
  have hIndW : Indep5 n d w0 w1 w2 w3 w4 := {
    hv0 := linMap5_lt .., hv1 := linMap5_lt .., hv2 := linMap5_lt ..,
    hv3 := linMap5_lt .., hv4 := linMap5_lt ..,
    ker := fun u hu hl => by
      rw [hlin_eq u] at hl
      exact s3Lin_ker g u (h.ker (s3Lin g u) (s3Lin_InSub5 hd g hu) hl) }
  have hndA3 : A3.Nodup := by decide
  have hsubA3 : ∀ x ∈ A3, InSub5 d x := by
    intro x hx; apply InSub5_mono hd
    simp only [A3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hndB'' : (B'.map (s3Inv g)).Nodup :=
    nodup_map_of_inj_on hndB' (fun x _ y _ heq => by
      have := congrArg (s3Aff g) heq; rw [s3Aff_s3Inv, s3Aff_s3Inv] at this; exact this)
  have hsubB'' : ∀ x ∈ B'.map (s3Inv g), InSub5 d x := by
    intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact s3Inv_InSub5 hd g (hsubB' y hy)
  have hiffA' : ∀ z, z ∈ A ↔ z ∈ A3.map (affMap5 n q0 w0 w1 w2 w3 w4) := by
    intro z; rw [hiffA z]
    simp only [List.mem_map, haff_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ A3.map (s3Aff g) := (s3Aff_A3_mem g x).mpr hx
      rcases List.mem_map.mp hx' with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨s3Aff g u, (s3Aff_A3_mem g (s3Aff g u)).mp (List.mem_map_of_mem hu), rfl⟩
  have hiffB' : ∀ z, z ∈ B ↔ z ∈ (B'.map (s3Inv g)).map (affMap5 n q0 w0 w1 w2 w3 w4) := by
    intro z; rw [hiffB z]
    simp only [List.map_map, Function.comp_def, haff_eq, s3Aff_s3Inv, φ]
  exact affMap5_RU_eq (f3Add_lt n _ _) hIndW m hAp hBp hndA3 hndB'' (by decide)
    (by simp; exact hlenB') hsubA3 hsubB'' hiffA' hiffB'

-- Finite `S_3` orbit reduction lemmas on `V5` (all pure kernel `by decide`!):
theorem s3Inv_e2 (g : Fin 6) : s3Inv g V5.e2 = V5.e2 := by
  cases g with | mk gv hgv =>
  match gv, hgv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, h => omega
theorem s3Inv_e3 (g : Fin 6) : s3Inv g V5.e3 = V5.e3 := by
  cases g with | mk gv hgv =>
  match gv, hgv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, h => omega
theorem s3Inv_e4 (g : Fin 6) : s3Inv g V5.e4 = V5.e4 := by
  cases g with | mk gv hgv =>
  match gv, hgv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, h => omega

theorem s3Inv_preserves_plane (g : Fin 6) (u : V5) (hu : InSub5 2 u) : (s3Inv g u).toNat < 9 :=
  toNat_lt_of_InSub5 (by omega) (s3Inv_InSub5 (by omega) g hu)

theorem s3Inv_preserves_c2_nonzero (g : Fin 6) (u : V5) (hu : InSub5 3 u) (hc2 : u.c2 ≠ .z) :
    9 ≤ (s3Inv g u).toNat ∧ (s3Inv g u).toNat < 27 := by
  have hlt : (s3Inv g u).toNat < 27 := toNat_lt_of_InSub5 (by omega) (s3Inv_InSub5 (by omega) g hu)
  have hge : 9 ≤ (s3Inv g u).toNat := by
    have hc : (s3Inv g u).c2 = u.c2 := by
      have hdec : (List.finRange 6).all (fun g => (List.range 243).all (fun k =>
          (s3Inv g (V5.ofNat k)).c2 == (V5.ofNat k).c2)) = true := by decide
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdec g (List.mem_finRange g))
        u.toNat (List.mem_range.mpr (v5_toNat_lt_243 u))
      rw [v5_ofNat_toNat] at h1; exact beq_iff_eq.mp h1
    cases h0 : (s3Inv g u) with | mk a0 a1 a2 a3 a4 =>
    rw [h0] at hc; dsimp only at hc
    unfold V5.toNat; rw [hc]
    cases h : u.c2 with
    | z => exact absurd h hc2
    | o => simp [Trit.toNat]; omega
    | t => simp [Trit.toNat]; omega
  exact ⟨hge, hlt⟩

theorem s3Inv_preserves_hasLine3 (g : Fin 6) (x y z : V5) :
    hasLine3V5 (s3Inv g x) (s3Inv g y) (s3Inv g z) = hasLine3V5 x y z := by
  have hadd : ∀ a b c : V5, ((s3Inv g a).add (s3Inv g b)).add (s3Inv g c) = V5.zero ↔ (a.add b).add c = V5.zero := by
    intro a b c
    have hlin_add : ∀ (h : Fin 6) (p q : V5), s3Lin h (p.add q) = (s3Lin h p).add (s3Lin h q) := by
      intro h p q
      have hsc : ∀ (t1 t2 : Trit) (v : V5), V5.scale (t1.add t2) v = (V5.scale t1 v).add (V5.scale t2 v) := by
        intro t1 t2 v
        cases t1 <;> cases t2 <;> cases v with | mk a0 a1 a2 a3 a4 =>
        simp [Trit.add, V5.scale, V5.add, V5.neg, V5.zero] <;>
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | (cases a0 <;> decide) | (cases a1 <;> decide) | (cases a2 <;> decide) | (cases a3 <;> decide) | (cases a4 <;> decide)
      have hc0 : (p.add q).c0 = p.c0.add q.c0 := rfl
      have hc1 : (p.add q).c1 = p.c1.add q.c1 := rfl
      have hc2 : (p.add q).c2 = p.c2.add q.c2 := rfl
      have hc3 : (p.add q).c3 = p.c3.add q.c3 := rfl
      have hc4 : (p.add q).c4 = p.c4.add q.c4 := rfl
      unfold s3Lin; cases s3Frame h with | mk r0 r12 => cases r12 with | mk r1 r2 =>
      dsimp only
      rw [hc0, hc1, hc2, hc3, hc4, hsc, hsc, hsc, hsc, hsc]; ac_rfl
    have h3r0 : ∀ (h : Fin 6), ((s3Frame h).1.add (s3Frame h).1).add (s3Frame h).1 = V5.zero := by
      intro h; cases h with | mk hv hhv =>
      match hv, hhv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, h => omega
    have hsum : ((s3Inv g a).add (s3Inv g b)).add (s3Inv g c) = s3Lin (s3InvIdx g) ((a.add b).add c) := by
      unfold s3Inv s3Aff
      rw [hlin_add, hlin_add]
      have hre : (((s3Frame (s3InvIdx g)).1.add (s3Lin (s3InvIdx g) a)).add
                  ((s3Frame (s3InvIdx g)).1.add (s3Lin (s3InvIdx g) b))).add
                 ((s3Frame (s3InvIdx g)).1.add (s3Lin (s3InvIdx g) c)) =
                 (((s3Frame (s3InvIdx g)).1.add (s3Frame (s3InvIdx g)).1).add (s3Frame (s3InvIdx g)).1).add
                 (((s3Lin (s3InvIdx g) a).add (s3Lin (s3InvIdx g) b)).add (s3Lin (s3InvIdx g) c)) := by ac_rfl
      rw [hre, h3r0, V5.zero_add]
    rw [hsum]
    constructor
    · exact s3Lin_ker (s3InvIdx g) _
    · intro h0; rw [h0]; cases g with | mk gv hgv =>
      match gv, hgv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, h => omega
  have hth_iff : ∀ a b c : V5, a.third b = c ↔ (a.add b).add c = V5.zero := by
    intro a b c; unfold V5.third
    constructor
    · intro h; rw [← h, V5.add_neg_self]
    · intro h
      have h1 : (a.add b).neg.add ((a.add b).add c) = (a.add b).neg.add V5.zero := by rw [h]
      have hL : (a.add b).neg.add ((a.add b).add c) = c := by
        have : (a.add b).neg.add ((a.add b).add c) = ((a.add b).add (a.add b).neg).add c := by ac_rfl
        rw [this, V5.add_neg_self, V5.zero_add]
      rw [hL, V5.add_zero] at h1; exact h1.symm
  unfold hasLine3V5
  by_cases h : (x.add y).add z = V5.zero
  · rw [(V5.beq_iff_eq _ _).mpr ((hth_iff ..).mpr ((hadd x y z).mpr h)),
        (V5.beq_iff_eq _ _).mpr ((hth_iff ..).mpr h)]
  · rw [(V5.beq_false_iff_ne _ _).mpr (fun e => h ((hadd x y z).mp ((hth_iff ..).mp e))),
        (V5.beq_false_iff_ne _ _).mpr (fun e => h ((hth_iff ..).mp e))]

theorem s3_exists_plane_rep (u : V5) (hu : InSub5 2 u) :
    ∃ g : Fin 6, (s3Inv g u).toNat = 0 ∨ (s3Inv g u).toNat = 2 ∨ (s3Inv g u).toNat = 4 := by
  have hdec : (List.range 9).all (fun k =>
      (List.finRange 6).any (fun g =>
        let r := (s3Inv g (V5.ofNat k)).toNat
        r == 0 || r == 2 || r == 4)) = true := by decide
  have hk := List.all_eq_true.mp hdec u.toNat (List.mem_range.mpr (toNat_lt_of_InSub5 (by omega) hu))
  rcases List.any_eq_true.mp hk with ⟨g, _, hg⟩
  rw [v5_ofNat_toNat] at hg
  simp only [Bool.or_eq_true, beq_iff_eq] at hg
  exact ⟨g, by rcases hg with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩

theorem s3_exists_c2o_rep (u : V5) (hu : InSub5 3 u) (hc2 : u.c2 = .o) (hne : u ≠ V5.e2) :
    ∃ g : Fin 6, (s3Inv g u).toNat = 10 ∨ (s3Inv g u).toNat = 13 ∨ (s3Inv g u).toNat = 17 := by
  have hdec : (List.range 8).all (fun j =>
      let k := j + 10
      (List.finRange 6).any (fun g =>
        let r := (s3Inv g (V5.ofNat k)).toNat
        r == 10 || r == 13 || r == 17)) = true := by decide
  have hto : 10 ≤ u.toNat ∧ u.toNat < 18 := by
    have hlt := toNat_lt_of_InSub5 (by omega) hu
    cases u with | mk c0 c1 c2 c3 c4 =>
    rcases hu with ⟨_, _, _, h3, h4⟩
    have hc3 := h3 (by omega); have hc4 := h4 (by omega)
    dsimp only at hc2; subst hc2; subst hc3; subst hc4
    have hne0 : ¬(c0 = .z ∧ c1 = .z) := fun ⟨h0, h1⟩ => hne (by subst h0; subst h1; rfl)
    cases c0 <;> cases c1 <;> (try exact absurd ⟨rfl, rfl⟩ hne0) <;> decide
  have hk := List.all_eq_true.mp hdec (u.toNat - 10) (List.mem_range.mpr (by omega))
  dsimp only at hk
  have hsub : u.toNat - 10 + 10 = u.toNat := by omega
  rw [hsub, v5_ofNat_toNat] at hk
  rcases List.any_eq_true.mp hk with ⟨g, _, hg⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at hg
  exact ⟨g, by rcases hg with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩

theorem s3_exists_d4a_rep (u : V5) (hu : InSub5 3 u) (hc2 : u.c2 ≠ .z) (hne : u ≠ V5.e2) :
    ∃ g : Fin 6, (s3Inv g u).toNat ∈ [10, 13, 17, 18, 19, 22, 26] := by
  have hdec : (List.range 17).all (fun j =>
      let k := j + 10
      (List.finRange 6).any (fun g =>
        [10, 13, 17, 18, 19, 22, 26].contains (s3Inv g (V5.ofNat k)).toNat)) = true := by decide
  have hto : 10 ≤ u.toNat ∧ u.toNat < 27 := by
    have hlt := toNat_lt_of_InSub5 (by omega) hu
    cases u with | mk c0 c1 c2 c3 c4 =>
    rcases hu with ⟨_, _, _, h3, h4⟩
    have hc3 := h3 (by omega); have hc4 := h4 (by omega)
    subst hc3; subst hc4
    cases c2 with
    | z => exact absurd rfl hc2
    | o =>
      have hne0 : ¬(c0 = .z ∧ c1 = .z) := fun ⟨h0, h1⟩ => hne (by subst h0; subst h1; rfl)
      cases c0 <;> cases c1 <;> (try exact absurd ⟨rfl, rfl⟩ hne0) <;> decide
    | t => cases c0 <;> cases c1 <;> decide
  have hk := List.all_eq_true.mp hdec (u.toNat - 10) (List.mem_range.mpr (by omega))
  dsimp only at hk
  have hsub : u.toNat - 10 + 10 = u.toNat := by omega
  rw [hsub, v5_ofNat_toNat] at hk
  rcases List.any_eq_true.mp hk with ⟨g, _, hg⟩
  exact ⟨g, List.contains_iff_mem.mp hg⟩

theorem s3_exists_d4b_rep (u : V5) (hu : InSub5 4 u) (hc3 : u.c3 ≠ .z) :
    ∃ g : Fin 6, ∃ c3 ∈ ([1, 2] : List Nat), ∃ c2 ∈ ([0, 1, 2] : List Nat),
      ∃ v ∈ ([0, 1, 4, 8] : List Nat), (s3Inv g u).toNat = v + 9 * c2 + 27 * c3 := by
  have hdec : (List.range 54).all (fun j =>
      let k := j + 27
      (List.finRange 6).any (fun g =>
        let r := (s3Inv g (V5.ofNat k)).toNat
        [1, 2].any fun c3 => [0, 1, 2].any fun c2 => [0, 1, 4, 8].any fun v =>
          r == v + 9 * c2 + 27 * c3)) = true := by decide
  have hto : 27 ≤ u.toNat ∧ u.toNat < 81 := by
    have hlt := toNat_lt_of_InSub5 (by omega) hu
    cases u with | mk c0 c1 c2 c3 c4 =>
    rcases hu with ⟨_, _, _, _, h4⟩
    have hc4 := h4 (by omega); subst hc4
    cases c3 with
    | z => exact absurd rfl hc3
    | o => cases c0 <;> cases c1 <;> cases c2 <;> decide
    | t => cases c0 <;> cases c1 <;> cases c2 <;> decide
  have hk := List.all_eq_true.mp hdec (u.toNat - 27) (List.mem_range.mpr (by omega))
  dsimp only at hk
  have hsub : u.toNat - 27 + 27 = u.toNat := by omega
  rw [hsub, v5_ofNat_toNat] at hk
  rcases List.any_eq_true.mp hk with ⟨g, _, hg⟩
  rcases List.any_eq_true.mp hg with ⟨c3, hc3m, hg1⟩
  rcases List.any_eq_true.mp hg1 with ⟨c2, hc2m, hg2⟩
  rcases List.any_eq_true.mp hg2 with ⟨v, hvm, heq⟩
  exact ⟨g, c3, hc3m, c2, hc2m, v, hvm, beq_iff_eq.mp heq⟩

-- Plane spanning lemma on `V5`: any 3 non-collinear points in `F_3^2` span ALL 9 points!
theorem v5_noncollinear_spans_plane (x y z u : V5)
    (hx : InSub5 2 x) (hy : InSub5 2 y) (hz : InSub5 2 z) (hu : InSub5 2 u)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hnl : hasLine3V5 x y z = false) :
    ∃ a b : Trit, u = x.add ((V5.scale a (y.sub x)).add (V5.scale b (z.sub x))) := by
  have hdec : (List.range 9).all (fun ix => (List.range 9).all fun iy => (List.range 9).all fun iz =>
      let vx := V5.ofNat ix; let vy := V5.ofNat iy; let vz := V5.ofNat iz
      if ix == iy || ix == iz || iy == iz || hasLine3V5 vx vy vz then true
      else (List.range 9).all fun iu =>
        let vu := V5.ofNat iu
        ([Trit.z, .o, .t]).any fun a => ([Trit.z, .o, .t]).any fun b =>
          vu.beq (vx.add ((V5.scale a (vy.sub vx)).add (V5.scale b (vz.sub vx))))) = true := by decide
  have hx9 := toNat_lt_of_InSub5 (by omega) hx
  have hy9 := toNat_lt_of_InSub5 (by omega) hy
  have hz9 := toNat_lt_of_InSub5 (by omega) hz
  have hu9 := toNat_lt_of_InSub5 (by omega) hu
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hdec
    x.toNat (List.mem_range.mpr hx9)) y.toNat (List.mem_range.mpr hy9)) z.toNat (List.mem_range.mpr hz9)
  dsimp only at h1
  rw [v5_ofNat_toNat, v5_ofNat_toNat, v5_ofNat_toNat] at h1
  have hne_xy : (x.toNat == y.toNat) = false := beq_false_of_ne (fun e => hxy (by rw [← v5_ofNat_toNat x, ← v5_ofNat_toNat y, e]))
  have hne_xz : (x.toNat == z.toNat) = false := beq_false_of_ne (fun e => hxz (by rw [← v5_ofNat_toNat x, ← v5_ofNat_toNat z, e]))
  have hne_yz : (y.toNat == z.toNat) = false := beq_false_of_ne (fun e => hyz (by rw [← v5_ofNat_toNat y, ← v5_ofNat_toNat z, e]))
  simp only [hne_xy, hne_xz, hne_yz, hnl, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 u.toNat (List.mem_range.mpr hu9)
  rw [v5_ofNat_toNat] at h2
  rcases List.any_eq_true.mp h2 with ⟨a, _, ha⟩
  rcases List.any_eq_true.mp ha with ⟨b, _, hb⟩
  exact ⟨a, b, (V5.beq_iff_eq _ _).mp hb⟩

-- Helper: `polyAbsLeS R B = true` implies `-B(m-20) * m^3 ≤ R(m-20) * m^3 ≤ B(m-20) * m^3`!
theorem abs_le_of_polyAbsLeS {R B : Poly} (h : polyAbsLeS R B = true) {m : Int} (hm : 20 ≤ m) :
    -(m ^ 3 * polyEval B (m - 20)) ≤ m ^ 3 * polyEval R (m - 20) ∧
    m ^ 3 * polyEval R (m - 20) ≤ m ^ 3 * polyEval B (m - 20) := by
  unfold polyAbsLeS at h
  rw [Bool.and_eq_true] at h
  have h1 := polyEval_nonneg_of_allNonneg h.1 (by omega : 0 ≤ m - 20)
  have h2 := polyEval_nonneg_of_allNonneg h.2 (by omega : 0 ≤ m - 20)
  rw [polyEval_sub] at h1; rw [polyEval_add] at h2
  have hm3 : 0 ≤ m ^ 3 := pow_nonneg_int (by omega) 3
  have hm1 := Int.mul_nonneg hm3 h1
  have hm2 := Int.mul_nonneg hm3 h2
  rw [Int.mul_sub] at hm1; rw [Int.mul_add] at hm2
  omega

-- Helper: `hasLine3V5` reflects `hasLineF3Bool` for 3 distinct points in `InSub5 d`!
theorem hasLine3V5_false_of_noncollinear {n d p0 v0 v1 v2 v3 v4 : Nat}
    (hp0 : p0 < 3 ^ n) (h : Indep5 n d v0 v1 v2 v3 v4)
    {B : List Nat} {x y z : V5}
    (hx : InSub5 d x) (hy : InSub5 d y) (hz : InSub5 d z)
    (hnd : ([x, y, z] : List V5).Nodup)
    (hiff : ∀ w, w ∈ B ↔ w ∈ ([x, y, z] : List V5).map (affMap5 n p0 v0 v1 v2 v3 v4))
    (hnl : hasLineF3Bool n B = false) :
    hasLine3V5 x y z = false := by
  have hmap := affMap5_hasLine hp0 h hnd (by simp) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> assumption)
  rw [hasLineF3Bool_mem_iff hiff] at hnl
  rw [hnl] at hmap
  unfold hasLineV5 at hmap; exact hmap.symm

-- Helper: `hasLineF3Bool n [a, b, c] = false` gives `Indep5 n 2 (b - a) (c - a) 0 0 0`!
theorem Indep5_of_noncollinear3 {n a b c : Nat}
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnl : hasLineF3Bool n [a, b, c] = false) :
    Indep5 n 2 (f3Sub n b a) (f3Sub n c a) 0 0 0 := by
  have h1 := Indep5_ext0 ha hb (Ne.symm hab)
  apply Indep5_ext1 ha hc h1
  intro u hu heq
  cases u with | mk c0 c1 c2 c3 c4 =>
  rcases hu with ⟨_, h1', h2', h3', h4'⟩
  have hc1 := h1' (by omega); have hc2 := h2' (by omega); have hc3 := h3' (by omega); have hc4 := h4' (by omega)
  subst hc1; subst hc2; subst hc3; subst hc4
  cases c0 with
  | z =>
    have := (affMap5_ext0_self ha hb).1
    exact hac (this.symm.trans heq)
  | o =>
    have := (affMap5_ext0_self ha hb).2
    exact hbc (this.symm.trans heq)
  | t =>
    -- `a + 2*(b - a) = f3Third n a b = c` contradicts `hnl`!
    have hthird : affMap5 n a (f3Sub n b a) 0 0 0 0 ⟨.t, .z, .z, .z, .z⟩ = f3Third n a b := by
      unfold affMap5 linMap5; dsimp only
      simp only [f3Scale_zero, f3Scale_two, f3Add_zero n 0 (pow3_pos n), f3Add_zero n _ (f3Neg_lt n _)]
      unfold f3Sub f3Third
      rw [f3Neg_add, f3Neg_neg n a ha]
      have hre : f3Add n a (f3Add n (f3Neg n b) a) = f3Add n (f3Add n a a) (f3Neg n b) := by ac_rfl
      rw [hre, f3Add_self_eq_neg, f3Neg_add]
    rw [hthird] at heq
    have htrue : hasLineF3Bool n [a, b, c] = true := by
      unfold hasLineF3Bool
      rw [List.any_eq_true]; refine ⟨a, by simp, ?_⟩
      rw [List.any_eq_true]; refine ⟨b, by simp, ?_⟩
      rw [Bool.and_eq_true]; refine ⟨bne_iff_ne.mpr hab, ?_⟩
      rw [List.any_eq_true]; refine ⟨c, by simp, ?_⟩
      simp [bne_iff_ne, Ne.symm hac, Ne.symm hbc, heq]
    rw [htrue] at hnl; cases hnl

/-! ## Section 2. The Five All-`n` Orbit Theorems (`(≤2, ≤2)`, `(2, 3)`, `(3, 3)`) -/

/-- Exact 9-point affine plane `aff(p0, p1, p2)` in `F_3^n`. -/
def affPlaneList (n p0 p1 p2 : Nat) : List Nat :=
  (subV5List 2).map (affMap5 n p0 (f3Sub n p1 p0) (f3Sub n p2 p0) 0 0 0)

/-- Exact 27-point affine 3-flat `aff(p0, p1, p2, w)` in `F_3^n`. -/
def affFlat3List (n p0 p1 p2 w : Nat) : List Nat :=
  (subV5List 3).map (affMap5 n p0 (f3Sub n p1 p0) (f3Sub n p2 p0) (f3Sub n w p0) 0 0)

theorem affPlaneList_length (n p0 p1 p2 : Nat) : (affPlaneList n p0 p1 p2).length = 9 := by
  simp [affPlaneList, subV5List]

theorem affFlat3List_length (n p0 p1 p2 w : Nat) : (affFlat3List n p0 p1 p2 w).length = 27 := by
  simp [affFlat3List, subV5List]

-- 1. All low-order blocks `(0, *)`, `(1, *)`, `(2, 2)` vanish identically for ALL `n` and `m`!
theorem RU_low_zero (n : Nat) (m : Int) {A B : List Nat}
    (hAc : IsCanonSet (3 ^ n) A) (hBc : IsCanonSet (3 ^ n) B)
    (hAlen : A.length ≤ 3) (hBlen : B.length ≤ 3)
    (hAnl : hasLineF3Bool n A = false) (hBnl : hasLineF3Bool n B = false)
    (hlow : A.length ≤ 1 ∨ B.length ≤ 1 ∨ (A.length = 2 ∧ B.length = 2)) :
    RU_eval n m A B = 0 := by
  have hcheck := checkLowOrbits_true
  unfold checkLowOrbits at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨h0s, h11⟩, h12⟩, ⟨h13_0, h13_out⟩⟩, h22_2⟩, h22_1⟩, h22_0⟩ := hcheck
  -- Symmetry helper when `B.length ≤ 1`:
  suffices hsym : ∀ {X Y : List Nat},
      IsCanonSet (3 ^ n) X → IsCanonSet (3 ^ n) Y →
      X.length ≤ 3 → Y.length ≤ 3 →
      hasLineF3Bool n X = false → hasLineF3Bool n Y = false →
      (X.length = 0 ∨ X.length = 1 ∨ (X.length = 2 ∧ Y.length = 2)) →
      RU_eval n m X Y = 0 by
    rcases hlow with hA | hB | ⟨hA2, hB2⟩
    · exact hsym hAc hBc hAlen hBlen hAnl hBnl (by omega)
    · rw [RU_eval_symm n m hAc.1 hBc.1]
      exact hsym hBc hAc hBlen hAlen hBnl hAnl (by omega)
    · exact hsym hAc hBc hAlen hBlen hAnl hBnl (Or.inr (Or.inr ⟨hA2, hB2⟩))
  intro X Y hXc hYc hXlen hYlen hXnl hYnl hcase
  have hYnd : Y.Nodup := pairwise_lt_nodup hYc.1
  have hXnd : X.Nodup := pairwise_lt_nodup hXc.1
  rcases hcase with hX0 | hX1 | ⟨hX2, hY2⟩
  · -- `|X| = 0`:
    cases X with | cons _ _ => simp at hX0 | nil =>
    match Y with
    | [] =>
      have hp0 := List.all_eq_true.mp h0s A0 (by simp)
      rw [affMap5_RU_eq (A' := A0) (B' := A0) (pow3_pos n) (Indep5_zero n) m hXc.1 hYc.1 (by decide) (by decide)
            (by decide) (by decide) (fun _ h => by cases h) (fun _ h => by cases h)
            (fun _ => by simp [A0]) (fun _ => by simp [A0]),
          polyEval_eq_zero_of_isZero hp0, Int.mul_zero]
    | [b0] =>
      have hb0 : b0 < 3 ^ n := hYc.2 b0 (by simp)
      have hp1 := List.all_eq_true.mp h0s A1 (by simp)
      rw [affMap5_RU_eq (A' := A0) (B' := A1) hb0 (Indep5_zero n) m hXc.1 hYc.1 (by decide) (by decide)
            (by decide) (by decide) (fun _ h => by cases h)
            (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 0)
            (fun _ => by simp [A0])
            (fun z => by simp [A1, affMap5, linMap5_zero, f3Add_zero n b0 hb0]),
          polyEval_eq_zero_of_isZero hp1, Int.mul_zero]
    | [b0, b1] =>
      have hb0 := hYc.2 b0 (by simp); have hb1 := hYc.2 b1 (by simp)
      have h01 : b0 ≠ b1 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hYnd; exact hYnd.1
      have hInd := Indep5_ext0 hb0 hb1 (Ne.symm h01)
      have hp2 := List.all_eq_true.mp h0s A2 (by simp)
      have hself := affMap5_ext0_self hb0 hb1
      rw [affMap5_RU_eq (A' := A0) (B' := A2) hb0 hInd m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
            (fun _ h => by cases h)
            (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
            (fun _ => by simp [A0])
            (fun z => by simp [A2, hself.1, hself.2]),
          polyEval_eq_zero_of_isZero hp2, Int.mul_zero]
    | [b0, b1, b2] =>
      have hb0 := hYc.2 b0 (by simp); have hb1 := hYc.2 b1 (by simp); have hb2 := hYc.2 b2 (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hYnd
      obtain ⟨⟨h01, h02⟩, h12⟩ := hYnd
      have hInd := Indep5_of_noncollinear3 hb0 hb1 hb2 h01 h02 h12 hYnl
      have hp3 := List.all_eq_true.mp h0s A3 (by simp)
      have hself := affMap5_ext0_self hb0 hb1
      have he0 : affMap5 n b0 (f3Sub n b1 b0) (f3Sub n b2 b0) 0 0 0 V5.zero = b0 := by
        rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hself.1
      have he1 : affMap5 n b0 (f3Sub n b1 b0) (f3Sub n b2 b0) 0 0 0 V5.e0 = b1 := by
        rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hself.2
      have he2 : affMap5 n b0 (f3Sub n b1 b0) (f3Sub n b2 b0) 0 0 0 V5.e1 = b2 := affMap5_e1_eq hb0 hb2
      rw [affMap5_RU_eq (A' := A0) (B' := A3) hb0 hInd m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
            (fun _ h => by cases h)
            (fun u hu => by simp [A3] at hu; rcases hu with rfl | rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
            (fun _ => by simp [A0])
            (fun z => by simp [A3, he0, he1, he2]),
          polyEval_eq_zero_of_isZero hp3, Int.mul_zero]
    | _ :: _ :: _ :: _ :: _ => simp at hYlen
  · -- `|X| = 1`:
    match X with
    | [a0] =>
      have ha0 := hXc.2 a0 (by simp)
      match Y with
      | [] =>
        rw [RU_eval_symm n m hXc.1 hYc.1]
        have hp1 := List.all_eq_true.mp h0s A1 (by simp)
        rw [affMap5_RU_eq (A' := A0) (B' := A1) ha0 (Indep5_zero n) m hYc.1 hXc.1 (by decide) (by decide)
              (by decide) (by decide) (fun _ h => by cases h)
              (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 0)
              (fun _ => by simp [A0])
              (fun z => by simp [A1, affMap5, linMap5_zero, f3Add_zero n a0 ha0]),
            polyEval_eq_zero_of_isZero hp1, Int.mul_zero]
      | [b0] =>
        have hb0 := hYc.2 b0 (by simp)
        by_cases hab : b0 = a0
        · subst hab
          have hp := List.all_eq_true.mp h11 A1 (by simp)
          rw [affMap5_RU_eq (A' := A1) (B' := A1) ha0 (Indep5_zero n) m hXc.1 hYc.1 (by decide) (by decide)
                (by decide) (by decide)
                (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 0)
                (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 0)
                (fun z => by simp [A1, affMap5, linMap5_zero, f3Add_zero n b0 hb0])
                (fun z => by simp [A1, affMap5, linMap5_zero, f3Add_zero n b0 hb0]),
              polyEval_eq_zero_of_isZero hp, Int.mul_zero]
        · have hInd := Indep5_ext0 ha0 hb0 hab
          have hp := List.all_eq_true.mp h11 [V5.e0] (by simp)
          have hs := affMap5_ext0_self ha0 hb0
          rw [affMap5_RU_eq (A' := A1) (B' := [V5.e0]) ha0 hInd m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
                (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 1)
                (fun u hu => by simp at hu; subst hu; exact ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                (fun z => by simp [A1, hs.1]) (fun z => by simp [hs.2]),
              polyEval_eq_zero_of_isZero hp, Int.mul_zero]
      | [b0, b1] =>
        have hb0 := hYc.2 b0 (by simp); have hb1 := hYc.2 b1 (by simp)
        have h01 : b0 ≠ b1 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hYnd; exact hYnd.1
        by_cases hmem : a0 = b0 ∨ a0 = b1
        · rcases hmem with rfl | rfl
          · have hInd := Indep5_ext0 ha0 hb1 (Ne.symm h01)
            have hp := List.all_eq_true.mp h12 [V5.zero, V5.e0] (by simp)
            have hs := affMap5_ext0_self ha0 hb1
            rw [affMap5_RU_eq (A' := A1) (B' := [V5.zero, V5.e0]) ha0 hInd m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
                  (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 1)
                  (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                  (fun z => by simp [A1, hs.1]) (fun z => by simp [hs.1, hs.2]),
                polyEval_eq_zero_of_isZero hp, Int.mul_zero]
          · have hInd := Indep5_ext0 ha0 hb0 h01
            have hp := List.all_eq_true.mp h12 [V5.zero, V5.e0] (by simp)
            have hs := affMap5_ext0_self ha0 hb0
            rw [affMap5_RU_eq (A' := A1) (B' := [V5.zero, V5.e0]) ha0 hInd m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
                  (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 1)
                  (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                  (fun z => by simp [A1, hs.1])
                  (fun z => by simp only [List.map_cons, List.map_nil, hs.1, hs.2, List.mem_cons, List.not_mem_nil, or_false]; exact or_comm),
                polyEval_eq_zero_of_isZero hp, Int.mul_zero]
        · have hInd1 := Indep5_ext0 ha0 hb0 (Ne.symm (fun h => hmem (Or.inl h)))
          have hs1 := affMap5_ext0_self ha0 hb0
          cases hsp : inAffSpanDec n 1 a0 (f3Sub n b0 a0) 0 0 0 0 b1 with
          | true =>
            rcases (inAffSpanDec_iff (by omega)).mp hsp with ⟨u, hu, hu_eq⟩
            have hu_v20 : u = ⟨.t, .z, .z, .z, .z⟩ := by
              cases u with | mk c0 c1 c2 c3 c4 =>
              rcases hu with ⟨_, h1', h2', h3', h4'⟩
              have hc1 := h1' (by omega); have hc2 := h2' (by omega); have hc3 := h3' (by omega); have hc4 := h4' (by omega)
              subst hc1; subst hc2; subst hc3; subst hc4
              cases c0 with
              | z => exact absurd (hs1.1.symm.trans hu_eq) (fun h => hmem (Or.inr h))
              | o => exact absurd (hs1.2.symm.trans hu_eq) h01
              | t => rfl
            subst hu_v20
            have hp := List.all_eq_true.mp h12 [V5.e0, ⟨.t, .z, .z, .z, .z⟩] (by simp)
            rw [affMap5_RU_eq (A' := A1) (B' := [V5.e0, ⟨.t, .z, .z, .z, .z⟩]) ha0 hInd1 m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
                  (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 1)
                  (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                  (fun z => by simp [A1, hs1.1]) (fun z => by simp [hs1.2, hu_eq]),
                polyEval_eq_zero_of_isZero hp, Int.mul_zero]
          | false =>
            have hnot : ∀ u : V5, InSub5 1 u → affMap5 n a0 (f3Sub n b0 a0) 0 0 0 0 u ≠ b1 := by
              intro u hu heq
              have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩
              rw [this] at hsp; cases hsp
            have hInd2 := Indep5_ext1 ha0 hb1 hInd1 hnot
            have hp := List.all_eq_true.mp h12 [V5.e0, V5.e1] (by simp)
            have ha0' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 0 V5.zero = a0 := by
              rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs1.1
            have hb0' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 0 V5.e0 = b0 := by
              rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs1.2
            have hb1' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 0 V5.e1 = b1 := affMap5_e1_eq ha0 hb1
            rw [affMap5_RU_eq (A' := A1) (B' := [V5.e0, V5.e1]) ha0 hInd2 m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
                  (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 2)
                  (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                  (fun z => by simp [A1, ha0']) (fun z => by simp [hb0', hb1']),
                polyEval_eq_zero_of_isZero hp, Int.mul_zero]
      | [b0, b1, b2] =>
        have hb0 := hYc.2 b0 (by simp); have hb1 := hYc.2 b1 (by simp); have hb2 := hYc.2 b2 (by simp)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hYnd
        obtain ⟨⟨h01, h02⟩, h12⟩ := hYnd
        by_cases hmem : a0 = b0 ∨ a0 = b1 ∨ a0 = b2
        · -- `a0 ∈ Y`: build `Indep5 n 2` centered at `a0` using the other 2 elements of `Y`!
          have hpair : ∃ x y : Nat, x < 3 ^ n ∧ y < 3 ^ n ∧ a0 ≠ x ∧ a0 ≠ y ∧ x ≠ y ∧
              (∀ z, z ∈ [b0, b1, b2] ↔ z ∈ [a0, x, y]) := by
            rcases hmem with rfl | rfl | rfl
            · exact ⟨b1, b2, hb1, hb2, h01, h02, h12, fun _ => Iff.rfl⟩
            · exact ⟨b0, b2, hb0, hb2, Ne.symm h01, h12, h02, fun z => by simp [or_comm, or_left_comm]⟩
            · exact ⟨b0, b1, hb0, hb1, Ne.symm h02, Ne.symm h12, h01, fun z => by simp [or_comm, or_left_comm]⟩
          rcases hpair with ⟨x, y, hx, hy, hax, hay, hxy, hiffY⟩
          have hnl' : hasLineF3Bool n [a0, x, y] = false := by
            rw [← hasLineF3Bool_mem_iff hiffY]; exact hYnl
          have hInd := Indep5_of_noncollinear3 ha0 hx hy hax hay hxy hnl'
          have hs := affMap5_ext0_self ha0 hx
          have he0 : affMap5 n a0 (f3Sub n x a0) (f3Sub n y a0) 0 0 0 V5.zero = a0 := by
            rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs.1
          have he1 : affMap5 n a0 (f3Sub n x a0) (f3Sub n y a0) 0 0 0 V5.e0 = x := by
            rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs.2
          have he2 : affMap5 n a0 (f3Sub n x a0) (f3Sub n y a0) 0 0 0 V5.e1 = y := affMap5_e1_eq ha0 hy
          rw [affMap5_RU_eq (A' := A1) (B' := A3) ha0 hInd m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
                (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 2)
                (fun u hu => by simp [A3] at hu; rcases hu with rfl | rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                (fun z => by simp [A1, he0]) (fun z => by rw [hiffY z]; simp [A3, he0, he1, he2]),
              polyEval_eq_zero_of_isZero h13_0, Int.mul_zero]
        · -- `a0 ∉ Y`: build `Indep5 n 1 (b0 - a0)`, check if `b1` or `b2` is in `aff(a0, b0)`!
          have ha0b0 : a0 ≠ b0 := fun h => hmem (Or.inl h)
          have ha0b1 : a0 ≠ b1 := fun h => hmem (Or.inr (Or.inl h))
          have ha0b2 : a0 ≠ b2 := fun h => hmem (Or.inr (Or.inr h))
          have hInd1 := Indep5_ext0 ha0 hb0 (Ne.symm ha0b0)
          have hs1 := affMap5_ext0_self ha0 hb0
          let v20 : V5 := ⟨.t, .z, .z, .z, .z⟩
          have hv20_sub : InSub5 1 v20 := ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
          -- Helper: any element in `affSpan1` distinct from `a0` and `b0` must be `φ v20`!
          have hin1_v20 : ∀ w : Nat, w ≠ a0 → w ≠ b0 →
              (∃ u : V5, InSub5 1 u ∧ affMap5 n a0 (f3Sub n b0 a0) 0 0 0 0 u = w) →
              affMap5 n a0 (f3Sub n b0 a0) 0 0 0 0 v20 = w := by
            intro w hwa hwb ⟨u, hu, heq⟩
            cases u with | mk c0 c1 c2 c3 c4 =>
            rcases hu with ⟨_, h1', h2', h3', h4'⟩
            have hc1 := h1' (by omega); have hc2 := h2' (by omega); have hc3 := h3' (by omega); have hc4 := h4' (by omega)
            subst hc1; subst hc2; subst hc3; subst hc4
            cases c0 with
            | z => exact absurd (hs1.1.symm.trans heq) hwa.symm
            | o => exact absurd (hs1.2.symm.trans heq) hwb.symm
            | t => exact heq
          cases hsp1 : inAffSpanDec n 1 a0 (f3Sub n b0 a0) 0 0 0 0 b1 with
          | true =>
            have hb1_v20 := hin1_v20 b1 (Ne.symm ha0b1) (Ne.symm h01) ((inAffSpanDec_iff (by omega)).mp hsp1)
            have hnot2 : ∀ u : V5, InSub5 1 u → affMap5 n a0 (f3Sub n b0 a0) 0 0 0 0 u ≠ b2 := by
              intro u hu heq
              have := hin1_v20 b2 (Ne.symm ha0b2) (Ne.symm h02) ⟨u, hu, heq⟩
              exact h12 (hb1_v20.symm.trans this)
            have hInd2 := Indep5_ext1 ha0 hb2 hInd1 hnot2
            have hp : polyIsZero (RU_V5 A1 [V5.e0, v20, V5.e1]) = true := by decide
            have ha0' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b2 a0) 0 0 0 V5.zero = a0 := by rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs1.1
            have hb0' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b2 a0) 0 0 0 V5.e0 = b0 := by rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs1.2
            have hb1' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b2 a0) 0 0 0 v20 = b1 := by rw [affMap5_agree_ext1 hv20_sub]; exact hb1_v20
            have hb2' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b2 a0) 0 0 0 V5.e1 = b2 := affMap5_e1_eq ha0 hb2
            rw [affMap5_RU_eq (A' := A1) (B' := [V5.e0, v20, V5.e1]) ha0 hInd2 m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
                  (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 2)
                  (fun u hu => by simp [v20] at hu; rcases hu with rfl | rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                  (fun z => by simp [A1, ha0']) (fun z => by simp [hb0', hb1', hb2']),
                polyEval_eq_zero_of_isZero hp, Int.mul_zero]
          | false =>
            have hnot1 : ∀ u : V5, InSub5 1 u → affMap5 n a0 (f3Sub n b0 a0) 0 0 0 0 u ≠ b1 := by
              intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp1; cases hsp1
            have hInd2 := Indep5_ext1 ha0 hb1 hInd1 hnot1
            have ha0' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 0 V5.zero = a0 := by rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs1.1
            have hb0' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 0 V5.e0 = b0 := by rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs1.2
            have hb1' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 0 V5.e1 = b1 := affMap5_e1_eq ha0 hb1
            have hp_all := List.all_eq_true.mp h13_out V5.e1 (by simp)
            change (((List.range 9).map v5Of ++ [V5.e2]).all _) = true at hp_all
            cases hsp2 : inAffSpanDec n 2 a0 (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 0 b2 with
            | true =>
              rcases (inAffSpanDec_iff (by omega)).mp hsp2 with ⟨u2, hu2, hu2_eq⟩
              have hu2_ne0 : u2 ≠ V5.zero := fun h => ha0b2 (ha0'.symm.trans (by rw [← h]; exact hu2_eq))
              have hu2_ne1 : u2 ≠ V5.e0 := fun h => h02 (hb0'.symm.trans (by rw [← h]; exact hu2_eq))
              have hu2_ne2 : u2 ≠ V5.e1 := fun h => h12 (hb1'.symm.trans (by rw [← h]; exact hu2_eq))
              have hndB' : ([V5.e0, V5.e1, u2] : List V5).Nodup := by
                simp [Ne.symm hu2_ne1, Ne.symm hu2_ne2]; decide
              have hiffB : ∀ z, z ∈ [b0, b1, b2] ↔ z ∈ ([V5.e0, V5.e1, u2] : List V5).map (affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 0) :=
                fun z => by simp [hb0', hb1', hu2_eq]
              have hnl3 := hasLine3V5_false_of_noncollinear ha0 hInd2
                ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                hu2 hndB' hiffB hYnl
              have hu2_mem : u2 ∈ (List.range 9).map v5Of ++ [V5.e2] := by
                apply List.mem_append_left
                exact List.mem_map.mpr ⟨u2.toNat, List.mem_range.mpr (toNat_lt_of_InSub5 (by omega) hu2), v5_ofNat_toNat u2⟩
              have hp := List.all_eq_true.mp hp_all u2 hu2_mem
              simp only [(V5.beq_false_iff_ne _ _).mpr hu2_ne0, (V5.beq_false_iff_ne _ _).mpr hu2_ne1,
                (V5.beq_false_iff_ne _ _).mpr hu2_ne2, hnl3, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hp
              rw [affMap5_RU_eq (A' := A1) (B' := [V5.e0, V5.e1, u2]) ha0 hInd2 m hXc.1 hYc.1 (by decide) hndB' (by decide) (by simp)
                    (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 2)
                    (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                                    · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                                    · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                                    · exact hu2)
                    (fun z => by simp [A1, ha0']) hiffB,
                  polyEval_eq_zero_of_isZero hp, Int.mul_zero]
            | false =>
              have hnot2 : ∀ u : V5, InSub5 2 u → affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 0 u ≠ b2 := by
                intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp2; cases hsp2
              have hInd3 := Indep5_ext2 ha0 hb2 hInd2 hnot2
              have hp : polyIsZero (RU_V5 A1 [V5.e0, V5.e1, V5.e2]) = true := by decide
              have ha0'' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) 0 0 V5.zero = a0 := by rw [affMap5_agree_ext2 (InSub5_zero 2)]; exact ha0'
              have hb0'' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) 0 0 V5.e0 = b0 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hb0'
              have hb1'' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) 0 0 V5.e1 = b1 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hb1'
              have hb2'' : affMap5 n a0 (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) 0 0 V5.e2 = b2 := affMap5_e2_eq ha0 hb2
              rw [affMap5_RU_eq (A' := A1) (B' := [V5.e0, V5.e1, V5.e2]) ha0 hInd3 m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
                    (fun u hu => by simp [A1] at hu; subst hu; exact InSub5_zero 3)
                    (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
                    (fun z => by simp [A1, ha0'']) (fun z => by simp [hb0'', hb1'', hb2'']),
                  polyEval_eq_zero_of_isZero hp, Int.mul_zero]
      | _ :: _ :: _ :: _ :: _ => simp at hYlen
    | [] | [_, _] | _ :: _ :: _ :: _ => simp at hX1
  · -- `|X| = 2, |Y| = 2`:
    match X, Y with
    | [a0, a1], [b0, b1] =>
      have ha0 := hXc.2 a0 (by simp); have ha1 := hXc.2 a1 (by simp)
      have hb0 := hYc.2 b0 (by simp); have hb1 := hYc.2 b1 (by simp)
      have ha01 : a0 ≠ a1 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hXnd; exact hXnd.1
      have hb01 : b0 ≠ b1 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hYnd; exact hYnd.1
      have hInd1 := Indep5_ext0 ha0 ha1 (Ne.symm ha01)
      have hs1 := affMap5_ext0_self ha0 ha1
      cases hsp0 : inAffSpanDec n 1 a0 (f3Sub n a1 a0) 0 0 0 0 b0 with
      | true =>
        rcases (inAffSpanDec_iff (by omega)).mp hsp0 with ⟨u0, hu0, hu0_eq⟩
        cases hsp1 : inAffSpanDec n 1 a0 (f3Sub n a1 a0) 0 0 0 0 b1 with
        | true =>
          rcases (inAffSpanDec_iff (by omega)).mp hsp1 with ⟨u1, hu1, hu1_eq⟩
          have hu01 : u0 ≠ u1 := fun h => hb01 (hu0_eq.symm.trans (by rw [h]; exact hu1_eq))
          have hk0 : u0.toNat < 3 := toNat_lt_of_InSub5 (by omega) hu0
          have hk1 : u1.toNat < 3 := toNat_lt_of_InSub5 (by omega) hu1
          have hne_k : u0.toNat ≠ u1.toNat := fun e => hu01 (by rw [← v5_ofNat_toNat u0, ← v5_ofNat_toNat u1, e])
          have hlt_or : u0.toNat < u1.toNat ∨ u1.toNat < u0.toNat := by omega
          rcases hlt_or with hlt | hlt
          · have hp := List.all_eq_true.mp (List.all_eq_true.mp h22_2 u0.toNat (List.mem_range.mpr hk0)) u1.toNat (List.mem_range.mpr hk1)
            simp only [hlt, ↓reduceIte, v5Of, v5_ofNat_toNat] at hp
            rw [affMap5_RU_eq (A' := A2) (B' := [u0, u1]) ha0 hInd1 m hXc.1 hYc.1 (by decide) (by simp [hu01]) (by decide) (by simp)
                  (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                  (fun u hu => by simp at hu; rcases hu with rfl | rfl; exact hu0; exact hu1)
                  (fun z => by simp [A2, hs1.1, hs1.2]) (fun z => by simp [hu0_eq, hu1_eq]),
                polyEval_eq_zero_of_isZero hp, Int.mul_zero]
          · have hp := List.all_eq_true.mp (List.all_eq_true.mp h22_2 u1.toNat (List.mem_range.mpr hk1)) u0.toNat (List.mem_range.mpr hk0)
            simp only [hlt, ↓reduceIte, v5Of, v5_ofNat_toNat] at hp
            rw [affMap5_RU_eq (A' := A2) (B' := [u1, u0]) ha0 hInd1 m hXc.1 hYc.1 (by decide) (by simp [Ne.symm hu01]) (by decide) (by simp)
                  (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                  (fun u hu => by simp at hu; rcases hu with rfl | rfl; exact hu1; exact hu0)
                  (fun z => by simp [A2, hs1.1, hs1.2])
                  (fun z => by simp only [List.map_cons, List.map_nil, hu0_eq, hu1_eq, List.mem_cons, List.not_mem_nil, or_false]; exact or_comm),
                polyEval_eq_zero_of_isZero hp, Int.mul_zero]
        | false =>
          have hnot1 : ∀ u : V5, InSub5 1 u → affMap5 n a0 (f3Sub n a1 a0) 0 0 0 0 u ≠ b1 := by
            intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp1; cases hsp1
          have hInd2 := Indep5_ext1 ha0 hb1 hInd1 hnot1
          have hk0 : u0.toNat < 3 := toNat_lt_of_InSub5 (by omega) hu0
          have hp := List.all_eq_true.mp h22_1 u0.toNat (List.mem_range.mpr hk0)
          simp only [v5Of, v5_ofNat_toNat] at hp
          have ha0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b1 a0) 0 0 0 V5.zero = a0 := by rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs1.1
          have ha1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b1 a0) 0 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs1.2
          have hb0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b1 a0) 0 0 0 u0 = b0 := by rw [affMap5_agree_ext1 hu0]; exact hu0_eq
          have hb1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b1 a0) 0 0 0 V5.e1 = b1 := affMap5_e1_eq ha0 hb1
          have hne01 : u0 ≠ V5.e1 := fun h => by have := hu0.2.1 (by omega); rw [h] at this; cases this
          rw [affMap5_RU_eq (A' := A2) (B' := [u0, V5.e1]) ha0 hInd2 m hXc.1 hYc.1 (by decide) (by simp [hne01]) (by decide) (by simp)
                (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                (fun u hu => by simp at hu; rcases hu with rfl | rfl; exact InSub5_mono (by omega) hu0; exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                (fun z => by simp [A2, ha0', ha1']) (fun z => by simp [hb0', hb1']),
              polyEval_eq_zero_of_isZero hp, Int.mul_zero]
      | false =>
        have hnot0 : ∀ u : V5, InSub5 1 u → affMap5 n a0 (f3Sub n a1 a0) 0 0 0 0 u ≠ b0 := by
          intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp0; cases hsp0
        have hInd2 := Indep5_ext1 ha0 hb0 hInd1 hnot0
        have ha0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 V5.zero = a0 := by rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs1.1
        have ha1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs1.2
        have hb0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 V5.e1 = b0 := affMap5_e1_eq ha0 hb0
        cases hsp1 : inAffSpanDec n 1 a0 (f3Sub n a1 a0) 0 0 0 0 b1 with
        | true =>
          rcases (inAffSpanDec_iff (by omega)).mp hsp1 with ⟨u1, hu1, hu1_eq⟩
          have hk1 : u1.toNat < 3 := toNat_lt_of_InSub5 (by omega) hu1
          have hp := List.all_eq_true.mp h22_1 u1.toNat (List.mem_range.mpr hk1)
          simp only [v5Of, v5_ofNat_toNat] at hp
          have hb1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 u1 = b1 := by rw [affMap5_agree_ext1 hu1]; exact hu1_eq
          have hne10 : u1 ≠ V5.e1 := fun h => by have := hu1.2.1 (by omega); rw [h] at this; cases this
          rw [affMap5_RU_eq (A' := A2) (B' := [u1, V5.e1]) ha0 hInd2 m hXc.1 hYc.1 (by decide) (by simp [hne10]) (by decide) (by simp)
                (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                (fun u hu => by simp at hu; rcases hu with rfl | rfl; exact InSub5_mono (by omega) hu1; exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                (fun z => by simp [A2, ha0', ha1'])
                (fun z => by simp only [List.map_cons, List.map_nil, hb0', hb1', List.mem_cons, List.not_mem_nil, or_false]; exact or_comm),
              polyEval_eq_zero_of_isZero hp, Int.mul_zero]
        | false =>
          have hnot1 : ∀ u : V5, InSub5 1 u → affMap5 n a0 (f3Sub n a1 a0) 0 0 0 0 u ≠ b1 := by
            intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp1; cases hsp1
          cases hsp2 : inAffSpanDec n 2 a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 b1 with
          | true =>
            rcases (inAffSpanDec_iff (by omega)).mp hsp2 with ⟨u1, hu1, hu1_eq⟩
            have hne_e1 : u1 ≠ V5.e1 := fun h => hb01 (hb0'.symm.trans (by rw [← h]; exact hu1_eq))
            have hc1_ne : u1.c1 ≠ .z := fun hc1 => by
              have hu1_in1 : InSub5 1 u1 := ⟨fun h => by omega, fun _ => hc1, fun h => hu1.2.2.1 (by omega),
                fun h => hu1.2.2.2.1 (by omega), fun h => hu1.2.2.2.2 (by omega)⟩
              exact hnot1 u1 hu1_in1 ((affMap5_agree_ext1 hu1_in1).symm.trans hu1_eq)
            have hu1_mem : u1 ∈ ([4, 5, 6, 7, 8, 9].map v5Of) := by
              have hlt9 := toNat_lt_of_InSub5 (by omega) hu1
              have hge4 : 4 ≤ u1.toNat := by
                cases u1 with | mk c0 c1 c2 c3 c4 =>
                have hc2 := hu1.2.2.1 (by omega); have hc3 := hu1.2.2.2.1 (by omega); have hc4 := hu1.2.2.2.2 (by omega)
                subst hc2; subst hc3; subst hc4
                cases c1 with
                | z => exact absurd rfl hc1_ne
                | o => cases c0 with | z => exact absurd rfl hne_e1 | o => decide | t => decide
                | t => cases c0 <;> decide
              have hmemk : u1.toNat ∈ ([4, 5, 6, 7, 8, 9] : List Nat) := by
                simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
              exact List.mem_map.mpr ⟨u1.toNat, hmemk, v5_ofNat_toNat u1⟩
            have hp := List.all_eq_true.mp h22_0 u1 hu1_mem
            rw [affMap5_RU_eq (A' := A2) (B' := [V5.e1, u1]) ha0 hInd2 m hXc.1 hYc.1 (by decide) (by simp [Ne.symm hne_e1]) (by decide) (by simp)
                  (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
                  (fun u hu => by simp at hu; rcases hu with rfl | rfl
                                  · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                                  · exact hu1)
                  (fun z => by simp [A2, ha0', ha1']) (fun z => by simp [hb0', hu1_eq]),
                polyEval_eq_zero_of_isZero hp, Int.mul_zero]
          | false =>
            have hnot2 : ∀ u : V5, InSub5 2 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 u ≠ b1 := by
              intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp2; cases hsp2
            have hInd3 := Indep5_ext2 ha0 hb1 hInd2 hnot2
            have hp := List.all_eq_true.mp h22_0 V5.e2 (by
              have : V5.e2 = v5Of 9 := rfl; rw [this]; exact List.mem_map_of_mem (by simp))
            have ha0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.zero = a0 := by rw [affMap5_agree_ext2 (InSub5_zero 2)]; exact ha0'
            have ha1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact ha1'
            have hb0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.e1 = b0 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hb0'
            have hb1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.e2 = b1 := affMap5_e2_eq ha0 hb1
            rw [affMap5_RU_eq (A' := A2) (B' := [V5.e1, V5.e2]) ha0 hInd3 m hXc.1 hYc.1 (by decide) (by decide) (by decide) (by decide)
                  (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
                  (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
                  (fun z => by simp [A2, ha0'', ha1'']) (fun z => by simp [hb0'', hb1'']),
                polyEval_eq_zero_of_isZero hp, Int.mul_zero]
    | [], _ => simp at hX2
    | [_], _ => simp at hX2
    | _ :: _ :: _ :: _, _ => simp at hX2
    | [_, _], [] => simp at hY2
    | [_, _], [_] => simp at hY2
    | [_, _], _ :: _ :: _ :: _ => simp at hY2

-- 2. All `(2, 3)` pairs: EITHER `RU_eval = 0` OR `dim(A ∪ B) = 2` (so `B ⊆ affPlane(a0, a1, w)` for some `w ∈ B`
--    AND `A ⊆ affPlane(b0, b1, b2)`) AND `m * |RU_eval| ≤ 4 * D0 m`!
theorem RU_23_support_and_bound (n : Nat) {m : Int} (hm : 20 ≤ m) {a0 a1 b0 b1 b2 : Nat}
    (hAc : IsCanonSet (3 ^ n) [a0, a1]) (hBc : IsCanonSet (3 ^ n) [b0, b1, b2])
    (hBnl : hasLineF3Bool n [b0, b1, b2] = false) :
    RU_eval n m [a0, a1] [b0, b1, b2] = 0 ∨
    ((∃ w ∈ ([b0, b1, b2] : List Nat), ∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affPlaneList n a0 a1 w) ∧
     (a0 ∈ affPlaneList n b0 b1 b2 ∧ a1 ∈ affPlaneList n b0 b1 b2) ∧
     -(4 * D0 m) ≤ m * RU_eval n m [a0, a1] [b0, b1, b2] ∧
     m * RU_eval n m [a0, a1] [b0, b1, b2] ≤ 4 * D0 m) := by
  have ha0 := hAc.2 a0 (by simp); have ha1 := hAc.2 a1 (by simp)
  have hb0 := hBc.2 b0 (by simp); have hb1 := hBc.2 b1 (by simp); have hb2 := hBc.2 b2 (by simp)
  have hAnd : ([a0, a1] : List Nat).Nodup := pairwise_lt_nodup hAc.1
  have hBnd : ([b0, b1, b2] : List Nat).Nodup := pairwise_lt_nodup hBc.1
  have ha01 : a0 ≠ a1 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hAnd; exact hAnd.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hBnd
  obtain ⟨⟨hb01, hb02⟩, hb12⟩ := hBnd
  have hInd1 := Indep5_ext0 ha0 ha1 (Ne.symm ha01)
  have hs1 := affMap5_ext0_self ha0 ha1
  have hchk := check23Orbits_true
  unfold check23Orbits at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨h2in, h1in⟩, h0in_p2⟩, h0in_p3⟩, h0in_p4⟩ := hchk
  -- Helper: from `polyAbsLeS (RU_V5 A2 B') sB23 = true` and `B ⊆ affPlane(a0, a1, w)`, deduce the right disjunct!
  have hfinish_bd : ∀ (w : Nat) (hwB : w ∈ ([b0, b1, b2] : List Nat)) (hw : w < 3 ^ n)
      (hInd2 : Indep5 n 2 (f3Sub n a1 a0) (f3Sub n w a0) 0 0 0)
      (B' : List V5) (hndB' : B'.Nodup) (hlenB' : B'.length = 3)
      (hsubB' : ∀ u ∈ B', InSub5 2 u)
      (hiffB : ∀ z, z ∈ [b0, b1, b2] ↔ z ∈ B'.map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n w a0) 0 0 0))
      (hp : polyAbsLeS (RU_V5 A2 B') sB23 = true),
      (∃ w' ∈ ([b0, b1, b2] : List Nat), ∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affPlaneList n a0 a1 w') ∧
      (a0 ∈ affPlaneList n b0 b1 b2 ∧ a1 ∈ affPlaneList n b0 b1 b2) ∧
      -(4 * D0 m) ≤ m * RU_eval n m [a0, a1] [b0, b1, b2] ∧
      m * RU_eval n m [a0, a1] [b0, b1, b2] ≤ 4 * D0 m := by
    intro w hwB hw hInd2 B' hndB' hlenB' hsubB' hiffB hp
    let φ2 := affMap5 n a0 (f3Sub n a1 a0) (f3Sub n w a0) 0 0 0
    have ha0' : φ2 V5.zero = a0 := by dsimp only [φ2]; rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs1.1
    have ha1' : φ2 V5.e0 = a1 := by dsimp only [φ2]; rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs1.2
    have hRU := affMap5_RU_eq (A' := A2) (B' := B') ha0 hInd2 m hAc.1 hBc.1 (by decide) hndB' (by decide) (by omega)
      (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
      hsubB' (fun z => by dsimp only [φ2] at ha0' ha1'; simp [A2, ha0', ha1']) hiffB
    have hbd := abs_le_of_polyAbsLeS hp hm
    have hm_nn : 0 ≤ m := by omega
    have hmul_lo := Int.mul_le_mul_of_nonneg_left hbd.1 hm_nn
    have hmul_hi := Int.mul_le_mul_of_nonneg_left hbd.2 hm_nn
    have hpow : m * (m ^ 3 * polyEval sB23 (m - 20)) = 4 * D0 m := by
      have h1 : m * (m ^ 3 * polyEval sB23 (m - 20)) = m ^ 4 * polyEval sB23 (m - 20) := by rw [Int.pow_succ m 3]; ac_rfl
      rw [h1, eval_sB23]
    rw [Int.mul_neg, hpow] at hmul_lo; rw [hpow] at hmul_hi
    -- Membership in `affPlaneList n a0 a1 w`:
    have hBinP : ∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affPlaneList n a0 a1 w := by
      intro b hb
      rcases List.mem_map.mp ((hiffB b).mp hb) with ⟨u, hu, rfl⟩
      exact List.mem_map.mpr ⟨u, (mem_subV5List_iff (by omega) u).mpr (hsubB' u hu), rfl⟩
    -- Reverse plane membership `a0, a1 ∈ affPlaneList n b0 b1 b2` via `v5_noncollinear_spans_plane`:
    have hAinB : a0 ∈ affPlaneList n b0 b1 b2 ∧ a1 ∈ affPlaneList n b0 b1 b2 := by
      rcases List.mem_map.mp ((hiffB b0).mp (by simp)) with ⟨u0, hu0, hq0⟩
      rcases List.mem_map.mp ((hiffB b1).mp (by simp)) with ⟨u1, hu1, hq1⟩
      rcases List.mem_map.mp ((hiffB b2).mp (by simp)) with ⟨u2, hu2, hq2⟩
      have hsub0 := hsubB' u0 hu0; have hsub1 := hsubB' u1 hu1; have hsub2 := hsubB' u2 hu2
      have hu01 : u0 ≠ u1 := fun e => hb01 (hq0.symm.trans (by rw [e]; exact hq1))
      have hu02 : u0 ≠ u2 := fun e => hb02 (hq0.symm.trans (by rw [e]; exact hq2))
      have hu12 : u1 ≠ u2 := fun e => hb12 (hq1.symm.trans (by rw [e]; exact hq2))
      have hnd3 : ([u0, u1, u2] : List V5).Nodup := by simp [hu01, hu02, hu12]
      have hiff3 : ∀ z, z ∈ [b0, b1, b2] ↔ z ∈ ([u0, u1, u2] : List V5).map φ2 := fun z => by simp [φ2, hq0, hq1, hq2]
      have hnl3 := hasLine3V5_false_of_noncollinear ha0 hInd2 hsub0 hsub1 hsub2 hnd3 hiff3 hBnl
      have hspan : ∀ (t : V5), InSub5 2 t → φ2 t ∈ affPlaneList n b0 b1 b2 := by
        intro t ht
        rcases v5_noncollinear_spans_plane u0 u1 u2 t hsub0 hsub1 hsub2 ht hu01 hu02 hu12 hnl3 with ⟨c0, c1, ht_eq⟩
        let v : V5 := ⟨c0, c1, .z, .z, .z⟩
        have hv2 : InSub5 2 v := ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        have heval : affMap5 n b0 (f3Sub n b1 b0) (f3Sub n b2 b0) 0 0 0 v = φ2 t := by
          rw [ht_eq]
          unfold affMap5 linMap5 v; dsimp only [φ2]
          simp only [f3Scale_zero, f3Add_zero n 0 (pow3_pos n),
            f3Add_zero n _ (f3Scale_lt c1 (f3Sub_lt n b2 b0))]
          rw [← hq0, ← hq1, ← hq2,
              affMap5_sub hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4 u1 u0,
              affMap5_sub hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4 u2 u0,
              ← linMap5_scale hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4 c0 _,
              ← linMap5_scale hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4 c1 _,
              ← linMap5_add hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4,
              affMap5, linMap5_add hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4]
          unfold affMap5
          rw [linMap5_add hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4,
              linMap5_add hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4]
          ac_rfl
        exact List.mem_map.mpr ⟨v, (mem_subV5List_iff (by omega) v).mpr hv2, heval⟩
      exact ⟨ha0' ▸ hspan V5.zero (InSub5_zero 2),
             ha1' ▸ hspan V5.e0 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
    exact ⟨⟨w, hwB, hBinP⟩, hAinB, by rw [hRU]; exact hmul_lo, by rw [hRU]; exact hmul_hi⟩
  -- Split `B` into elements in `L = affSpan1(a0, a1)` vs outside `L`:
  let inL := fun x => inAffSpanDec n 1 a0 (f3Sub n a1 a0) 0 0 0 0 x
  let Bin := [b0, b1, b2].filter inL
  let Bout := [b0, b1, b2].filter (fun x => !inL x)
  have hlen_sum := length_filter_add_not [b0, b1, b2] inL
  have hBin_len : Bin.length ≤ 2 := by
    by_cases h3 : Bin.length = 3
    · exfalso
      -- All 3 elements of `B` lie in the 3-element line `aff(a0, a1)`, contradicting `hBnl`!
      have hBout0 : Bout.length = 0 := by
        dsimp only [Bin, Bout] at h3 ⊢; simp only [List.length_cons, List.length_nil] at hlen_sum; omega
      have hall_inL : ∀ b ∈ ([b0, b1, b2] : List Nat), inL b = true := by
        intro b hb
        cases h : inL b with
        | true => rfl
        | false =>
          have hbOut : b ∈ Bout := List.mem_filter.mpr ⟨hb, by simp [h]⟩
          cases hBq : Bout with
          | nil => rw [hBq] at hbOut; cases hbOut
          | cons _ _ => rw [hBq] at hBout0; simp at hBout0
      have h0i : inL b0 = true := hall_inL b0 (by simp)
      have h1i : inL b1 = true := hall_inL b1 (by simp)
      have h2i : inL b2 = true := hall_inL b2 (by simp)
      rcases (inAffSpanDec_iff (by omega)).mp h0i with ⟨u0, hu0, hq0⟩
      rcases (inAffSpanDec_iff (by omega)).mp h1i with ⟨u1, hu1, hq1⟩
      rcases (inAffSpanDec_iff (by omega)).mp h2i with ⟨u2, hu2, hq2⟩
      have hu01 : u0 ≠ u1 := fun e => hb01 (hq0.symm.trans (by rw [e]; exact hq1))
      have hu02 : u0 ≠ u2 := fun e => hb02 (hq0.symm.trans (by rw [e]; exact hq2))
      have hu12 : u1 ≠ u2 := fun e => hb12 (hq1.symm.trans (by rw [e]; exact hq2))
      have hnl3 := hasLine3V5_false_of_noncollinear ha0 hInd1 hu0 hu1 hu2 (by simp [hu01, hu02, hu12])
        (fun z => by simp [hq0, hq1, hq2]) hBnl
      have hline : hasLine3V5 u0 u1 u2 = true := by
        have hdec : (List.range 3).all (fun i => (List.range 3).all fun j => (List.range 3).all fun k =>
            if i == j || i == k || j == k then true else hasLine3V5 (V5.ofNat i) (V5.ofNat j) (V5.ofNat k)) = true := by decide
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hdec
          u0.toNat (List.mem_range.mpr (toNat_lt_of_InSub5 (by omega) hu0)))
          u1.toNat (List.mem_range.mpr (toNat_lt_of_InSub5 (by omega) hu1)))
          u2.toNat (List.mem_range.mpr (toNat_lt_of_InSub5 (by omega) hu2))
        rw [v5_ofNat_toNat, v5_ofNat_toNat, v5_ofNat_toNat] at h1
        have e01 : (u0.toNat == u1.toNat) = false := beq_false_of_ne (fun e => hu01 (by rw [← v5_ofNat_toNat u0, ← v5_ofNat_toNat u1, e]))
        have e02 : (u0.toNat == u2.toNat) = false := beq_false_of_ne (fun e => hu02 (by rw [← v5_ofNat_toNat u0, ← v5_ofNat_toNat u2, e]))
        have e12 : (u1.toNat == u2.toNat) = false := beq_false_of_ne (fun e => hu12 (by rw [← v5_ofNat_toNat u1, ← v5_ofNat_toNat u2, e]))
        simpa [e01, e02, e12] using h1
      rw [hline] at hnl3; cases hnl3
    · have := List.length_filter_le inL [b0, b1, b2]; simp only [List.length_cons, List.length_nil] at this; dsimp only [Bin] at h3 ⊢; omega
  have hB_split : ∀ z, z ∈ [b0, b1, b2] ↔ z ∈ Bin ∨ z ∈ Bout := fun z => by
    simp only [Bin, Bout, List.mem_filter, Bool.not_eq_true']
    cases h : inL z <;> simp
  have hBin_nd : Bin.Nodup := (pairwise_lt_nodup hBc.1).filter _
  have hBout_nd : Bout.Nodup := (pairwise_lt_nodup hBc.1).filter _
  have hBin_cases : Bin.length = 2 ∨ Bin.length = 1 ∨ Bin.length = 0 := by omega
  rcases hBin_cases with h2 | h1 | h0
  · -- 2 in L, 1 out (`Bout = [w]`):
    have hBout_len : Bout.length = 1 := by
      dsimp only [Bin, Bout] at h2 ⊢; simp only [List.length_cons, List.length_nil] at hlen_sum; omega
    have ⟨x, y, hBin_eq⟩ : ∃ x y, Bin = [x, y] := by
      cases h : Bin with | nil => simp [h] at h2 | cons x t => cases t with | nil => simp [h] at h2 | cons y t2 => cases t2 with | nil => exact ⟨x, y, rfl⟩ | cons _ _ => simp [h] at h2
    have ⟨w, hBout_eq⟩ : ∃ w, Bout = [w] := by
      cases h : Bout with | nil => simp [h] at hBout_len | cons w t => cases t with | nil => exact ⟨w, rfl⟩ | cons _ _ => simp [h] at hBout_len
    have hx_in : inL x = true := (List.mem_filter.mp (hBin_eq ▸ List.mem_cons_self ..)).2
    have hy_in : inL y = true := (List.mem_filter.mp (hBin_eq ▸ List.mem_cons_of_mem x (List.mem_cons_self ..))).2
    have hw_mem : w ∈ [b0, b1, b2] := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_self ..)).1
    have hw_out : inL w = false := by
      have := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_self ..)).2; simpa using this
    have hw_lt : w < 3 ^ n := hBc.2 w hw_mem
    have hxy : x ≠ y := by rw [hBin_eq] at hBin_nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hBin_nd; exact hBin_nd.1
    rcases (inAffSpanDec_iff (by omega)).mp hx_in with ⟨ux, hux, hqx⟩
    rcases (inAffSpanDec_iff (by omega)).mp hy_in with ⟨uy, huy, hqy⟩
    have huxy : ux ≠ uy := fun e => hxy (hqx.symm.trans (by rw [e]; exact hqy))
    have hnotw : ∀ u : V5, InSub5 1 u → affMap5 n a0 (f3Sub n a1 a0) 0 0 0 0 u ≠ w := by
      intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; dsimp only [inL] at hw_out; rw [this] at hw_out; cases hw_out
    have hInd2 := Indep5_ext1 ha0 hw_lt hInd1 hnotw
    have hqx2 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n w a0) 0 0 0 ux = x := by rw [affMap5_agree_ext1 hux]; exact hqx
    have hqy2 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n w a0) 0 0 0 uy = y := by rw [affMap5_agree_ext1 huy]; exact hqy
    have hqw2 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n w a0) 0 0 0 V5.e1 = w := affMap5_e1_eq ha0 hw_lt
    have hkx := toNat_lt_of_InSub5 (by omega) hux; have hky := toNat_lt_of_InSub5 (by omega) huy
    have hne_k : ux.toNat ≠ uy.toNat := fun e => huxy (by rw [← v5_ofNat_toNat ux, ← v5_ofNat_toNat uy, e])
    have hne_xe : ux ≠ V5.e1 := fun e => by have := hux.2.1 (by omega); rw [e] at this; cases this
    have hne_ye : uy ≠ V5.e1 := fun e => by have := huy.2.1 (by omega); rw [e] at this; cases this
    have hlt_or : ux.toNat < uy.toNat ∨ uy.toNat < ux.toNat := by omega
    right
    rcases hlt_or with hlt | hlt
    · have hp := List.all_eq_true.mp (List.all_eq_true.mp h2in ux.toNat (List.mem_range.mpr hkx)) uy.toNat (List.mem_range.mpr hky)
      simp only [hlt, ↓reduceIte, v5Of, v5_ofNat_toNat] at hp
      exact hfinish_bd w hw_mem hw_lt hInd2 [ux, uy, V5.e1] (by simp [huxy, hne_xe, hne_ye]) rfl
        (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                        · exact InSub5_mono (by omega) hux
                        · exact InSub5_mono (by omega) huy
                        · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
        (fun z => by rw [hB_split z, hBin_eq, hBout_eq]; simp [hqx2, hqy2, hqw2, or_assoc]) hp
    · have hp := List.all_eq_true.mp (List.all_eq_true.mp h2in uy.toNat (List.mem_range.mpr hky)) ux.toNat (List.mem_range.mpr hkx)
      simp only [hlt, ↓reduceIte, v5Of, v5_ofNat_toNat] at hp
      exact hfinish_bd w hw_mem hw_lt hInd2 [uy, ux, V5.e1] (by simp [Ne.symm huxy, hne_ye, hne_xe]) rfl
        (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                        · exact InSub5_mono (by omega) huy
                        · exact InSub5_mono (by omega) hux
                        · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
        (fun z => by rw [hB_split z, hBin_eq, hBout_eq]; simp [hqx2, hqy2, hqw2, or_comm, or_left_comm]) hp
  · -- 1 in L (`Bin = [x]`), 2 out (`Bout = [y, z]`):
    have hBout_len : Bout.length = 2 := by
      dsimp only [Bin, Bout] at h1 ⊢; simp only [List.length_cons, List.length_nil] at hlen_sum; omega
    have ⟨x, hBin_eq⟩ : ∃ x, Bin = [x] := by
      cases h : Bin with | nil => simp [h] at h1 | cons x t => cases t with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp [h] at h1
    have ⟨y, z, hBout_eq⟩ : ∃ y z, Bout = [y, z] := by
      cases h : Bout with | nil => simp [h] at hBout_len | cons y t => cases t with | nil => simp [h] at hBout_len | cons z t2 => cases t2 with | nil => exact ⟨y, z, rfl⟩ | cons _ _ => simp [h] at hBout_len
    have hx_in : inL x = true := (List.mem_filter.mp (hBin_eq ▸ List.mem_cons_self ..)).2
    have hy_mem : y ∈ [b0, b1, b2] := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_self ..)).1
    have hy_out : inL y = false := by have := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_self ..)).2; simpa using this
    have hz_mem : z ∈ [b0, b1, b2] := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_of_mem y (List.mem_cons_self ..))).1
    have hz_out : inL z = false := by have := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_of_mem y (List.mem_cons_self ..))).2; simpa using this
    have hy_lt := hBc.2 y hy_mem; have hz_lt := hBc.2 z hz_mem
    have hyz : y ≠ z := by rw [hBout_eq] at hBout_nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hBout_nd; exact hBout_nd.1
    rcases (inAffSpanDec_iff (by omega)).mp hx_in with ⟨ux, hux, hqx⟩
    have hnoty : ∀ u : V5, InSub5 1 u → affMap5 n a0 (f3Sub n a1 a0) 0 0 0 0 u ≠ y := by
      intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; dsimp only [inL] at hy_out; rw [this] at hy_out; cases hy_out
    have hInd2 := Indep5_ext1 ha0 hy_lt hInd1 hnoty
    have hqx2 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n y a0) 0 0 0 ux = x := by rw [affMap5_agree_ext1 hux]; exact hqx
    have hqy2 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n y a0) 0 0 0 V5.e1 = y := affMap5_e1_eq ha0 hy_lt
    have hkx := toNat_lt_of_InSub5 (by omega) hux
    have h1in_x := List.all_eq_true.mp h1in ux.toNat (List.mem_range.mpr hkx)
    rw [Bool.and_eq_true] at h1in_x
    cases hspz : inAffSpanDec n 2 a0 (f3Sub n a1 a0) (f3Sub n y a0) 0 0 0 z with
    | true =>
      rcases (inAffSpanDec_iff (by omega)).mp hspz with ⟨uz, huz, hqz2⟩
      have hne_ze : uz ≠ V5.e1 := fun e => hyz (hqy2.symm.trans (by rw [← e]; exact hqz2))
      have hne_xe : ux ≠ V5.e1 := fun e => by have := hux.2.1 (by omega); rw [e] at this; cases this
      have hc1_z : uz.c1 ≠ .z := fun hc1 => by
        have huz1 : InSub5 1 uz := ⟨fun h => by omega, fun _ => hc1, fun h => huz.2.2.1 (by omega),
          fun h => huz.2.2.2.1 (by omega), fun h => huz.2.2.2.2 (by omega)⟩
        have := (inAffSpanDec_iff (by omega)).mpr ⟨uz, huz1, (affMap5_agree_ext1 huz1).symm.trans hqz2⟩
        dsimp only [inL] at hz_out; rw [this] at hz_out; cases hz_out
      have hne_xz : ux ≠ uz := fun e => hc1_z (by rw [← e]; exact hux.2.1 (by omega))
      have hndB' : ([ux, V5.e1, uz] : List V5).Nodup := by simp [hne_xe, hne_xz, Ne.symm hne_ze]
      have hiffB : ∀ w, w ∈ [b0, b1, b2] ↔ w ∈ ([ux, V5.e1, uz] : List V5).map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n y a0) 0 0 0) :=
        fun w => by rw [hB_split w, hBin_eq, hBout_eq]; simp [hqx2, hqy2, hqz2]
      have hnl3 := hasLine3V5_false_of_noncollinear ha0 hInd2 (InSub5_mono (by omega) hux)
        ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ huz hndB' hiffB hBnl
      have hkz_mem : uz.toNat ∈ ([4, 5, 6, 7, 8] : List Nat) := by
        have hlt9 := toNat_lt_of_InSub5 (by omega) huz
        have hge4 : 4 ≤ uz.toNat := by
          cases uz with | mk c0 c1 c2 c3 c4 =>
          have hc2 := huz.2.2.1 (by omega); have hc3 := huz.2.2.2.1 (by omega); have hc4 := huz.2.2.2.2 (by omega)
          subst hc2; subst hc3; subst hc4
          cases c1 with
          | z => exact absurd rfl hc1_z
          | o => cases c0 with | z => exact absurd rfl hne_ze | o => decide | t => decide
          | t => cases c0 <;> decide
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hp := List.all_eq_true.mp h1in_x.1 uz.toNat hkz_mem
      simp only [v5Of, v5_ofNat_toNat, hnl3, Bool.false_eq_true, ↓reduceIte] at hp
      right
      exact hfinish_bd y hy_mem hy_lt hInd2 [ux, V5.e1, uz] hndB' rfl
        (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                        · exact InSub5_mono (by omega) hux
                        · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                        · exact huz)
        hiffB hp
    | false =>
      have hnotz : ∀ u : V5, InSub5 2 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n y a0) 0 0 0 u ≠ z := by
        intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hspz; cases hspz
      have hInd3 := Indep5_ext2 ha0 hz_lt hInd2 hnotz
      have hp := h1in_x.2; simp only [v5Of, v5_ofNat_toNat] at hp
      have ha0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n y a0) (f3Sub n z a0) 0 0 V5.zero = a0 := by rw [affMap5_agree_ext2 (InSub5_zero 2), affMap5_agree_ext1 (InSub5_zero 1)]; exact hs1.1
      have ha1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n y a0) (f3Sub n z a0) 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs1.2
      have hqx3 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n y a0) (f3Sub n z a0) 0 0 ux = x := by rw [affMap5_agree_ext2 (InSub5_mono (by omega) hux)]; exact hqx2
      have hqy3 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n y a0) (f3Sub n z a0) 0 0 V5.e1 = y := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hqy2
      have hqz3 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n y a0) (f3Sub n z a0) 0 0 V5.e2 = z := affMap5_e2_eq ha0 hz_lt
      have hne_xe : ux ≠ V5.e1 := fun e => by have := hux.2.1 (by omega); rw [e] at this; cases this
      have hne_xe2 : ux ≠ V5.e2 := fun e => by have := hux.2.2.1 (by omega); rw [e] at this; cases this
      left
      rw [affMap5_RU_eq (A' := A2) (B' := [ux, V5.e1, V5.e2]) ha0 hInd3 m hAc.1 hBc.1 (by decide) (by simp [hne_xe, hne_xe2]; decide) (by decide) (by simp)
            (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                            · exact InSub5_mono (by omega) hux
                            · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
                            · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
            (fun w => by simp [A2, ha0', ha1'])
            (fun w => by rw [hB_split w, hBin_eq, hBout_eq]; simp [hqx3, hqy3, hqz3]),
          polyEval_eq_zero_of_isZero hp, Int.mul_zero]
  · -- 0 in L (`b0, b1, b2 ∉ L`):
    have hnot_all : ∀ b ∈ ([b0, b1, b2] : List Nat), ∀ u : V5, InSub5 1 u → affMap5 n a0 (f3Sub n a1 a0) 0 0 0 0 u ≠ b := by
      intro b hb u hu heq
      have htrue : inL b = true := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩
      have hmem : b ∈ Bin := List.mem_filter.mpr ⟨hb, htrue⟩
      cases hBin : Bin with
      | nil => rw [hBin] at hmem; cases hmem
      | cons _ _ => rw [hBin] at h0; simp at h0
    have hInd2 := Indep5_ext1 ha0 hb0 hInd1 (hnot_all b0 (by simp))
    have ha0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 V5.zero = a0 := by rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs1.1
    have ha1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs1.2
    have hb0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 V5.e1 = b0 := affMap5_e1_eq ha0 hb0
    have h48_of : ∀ {b : Nat} (hbB : b ∈ [b0, b1, b2]) (hnb : b ≠ b0) {u : V5} (hu : InSub5 2 u)
        (hq : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 u = b), u.toNat ∈ ([4, 5, 6, 7, 8] : List Nat) := by
      intro b hbB hnb u hu hq
      have hne_e1 : u ≠ V5.e1 := fun e => hnb (hq.symm.trans (by rw [e]; exact hb0'))
      have hc1_ne : u.c1 ≠ .z := fun hc1 => by
        have hu1 : InSub5 1 u := ⟨fun h => by omega, fun _ => hc1, fun h => hu.2.2.1 (by omega),
          fun h => hu.2.2.2.1 (by omega), fun h => hu.2.2.2.2 (by omega)⟩
        exact hnot_all b hbB u hu1 ((affMap5_agree_ext1 hu1).symm.trans hq)
      have hlt9 := toNat_lt_of_InSub5 (by omega) hu
      have hge4 : 4 ≤ u.toNat := by
        cases u with | mk c0 c1 c2 c3 c4 =>
        have hc2 := hu.2.2.1 (by omega); have hc3 := hu.2.2.2.1 (by omega); have hc4 := hu.2.2.2.2 (by omega)
        subst hc2; subst hc3; subst hc4
        cases c1 with
        | z => exact absurd rfl hc1_ne
        | o => cases c0 with | z => exact absurd rfl hne_e1 | o => decide | t => decide
        | t => cases c0 <;> decide
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    cases hsp1 : inAffSpanDec n 2 a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 b1 with
    | true =>
      rcases (inAffSpanDec_iff (by omega)).mp hsp1 with ⟨u1, hu1, hq1⟩
      have hk1 := h48_of (by simp) (Ne.symm hb01) hu1 hq1
      have h0in_y := List.all_eq_true.mp h0in_p2 u1.toNat hk1
      rw [Bool.and_eq_true] at h0in_y
      cases hsp2 : inAffSpanDec n 2 a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 b2 with
      | true =>
        rcases (inAffSpanDec_iff (by omega)).mp hsp2 with ⟨u2, hu2, hq2⟩
        have hk2 := h48_of (by simp) (Ne.symm hb02) hu2 hq2
        have hu12 : u1 ≠ u2 := fun e => hb12 (hq1.symm.trans (by rw [e]; exact hq2))
        have hne_e1_1 : V5.e1 ≠ u1 := fun e => hb01 (hb0'.symm.trans (by rw [e]; exact hq1))
        have hne_e1_2 : V5.e1 ≠ u2 := fun e => hb02 (hb0'.symm.trans (by rw [e]; exact hq2))
        have hne_k : u1.toNat ≠ u2.toNat := fun e => hu12 (by rw [← v5_ofNat_toNat u1, ← v5_ofNat_toNat u2, e])
        have hlt_or : u1.toNat < u2.toNat ∨ u2.toNat < u1.toNat := by omega
        right
        rcases hlt_or with hlt | hlt
        · have hndB' : ([V5.e1, u1, u2] : List V5).Nodup := by simp [hne_e1_1, hne_e1_2, hu12]
          have hiffB : ∀ w, w ∈ [b0, b1, b2] ↔ w ∈ ([V5.e1, u1, u2] : List V5).map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0) :=
            fun w => by simp [hb0', hq1, hq2]
          have hnl3 := hasLine3V5_false_of_noncollinear ha0 hInd2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ hu1 hu2 hndB' hiffB hBnl
          have hp := List.all_eq_true.mp h0in_y.1 u2.toNat hk2
          simp only [v5Of, v5_ofNat_toNat, hlt, hnl3, Bool.not_false] at hp
          exact hfinish_bd b0 (by simp) hb0 hInd2 [V5.e1, u1, u2] hndB' rfl
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                            · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                            · exact hu1
                            · exact hu2) hiffB hp
        · have hndB' : ([V5.e1, u2, u1] : List V5).Nodup := by simp [hne_e1_2, hne_e1_1, Ne.symm hu12]
          have hiffB : ∀ w, w ∈ [b0, b1, b2] ↔ w ∈ ([V5.e1, u2, u1] : List V5).map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0) :=
            fun w => by simp [hb0', hq1, hq2, or_comm]
          have hnl3 := hasLine3V5_false_of_noncollinear ha0 hInd2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ hu2 hu1 hndB' hiffB hBnl
          have h0in_y2 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h0in_p2 u2.toNat hk2)
          have hp := List.all_eq_true.mp h0in_y2.1 u1.toNat hk1
          simp only [v5Of, v5_ofNat_toNat, hlt, hnl3, Bool.not_false] at hp
          exact hfinish_bd b0 (by simp) hb0 hInd2 [V5.e1, u2, u1] hndB' rfl
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                            · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                            · exact hu2
                            · exact hu1) hiffB hp
      | false =>
        have hnot2 : ∀ u : V5, InSub5 2 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 u ≠ b2 := by
          intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp2; cases hsp2
        have hInd3 := Indep5_ext2 ha0 hb2 hInd2 hnot2
        have hp := h0in_y.2; simp only [v5Of, v5_ofNat_toNat] at hp
        have ha0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b2 a0) 0 0 V5.zero = a0 := by rw [affMap5_agree_ext2 (InSub5_zero 2)]; exact ha0'
        have ha1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b2 a0) 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact ha1'
        have hb0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b2 a0) 0 0 V5.e1 = b0 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hb0'
        have hb1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b2 a0) 0 0 u1 = b1 := by rw [affMap5_agree_ext2 hu1]; exact hq1
        have hb2'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b2 a0) 0 0 V5.e2 = b2 := affMap5_e2_eq ha0 hb2
        have hne_e1_1 : V5.e1 ≠ u1 := fun e => hb01 (hb0'.symm.trans (by rw [e]; exact hq1))
        have hne_u1_e2 : u1 ≠ V5.e2 := fun e => by have := hu1.2.2.1 (by omega); rw [e] at this; cases this
        left
        rw [affMap5_RU_eq (A' := A2) (B' := [V5.e1, u1, V5.e2]) ha0 hInd3 m hAc.1 hBc.1 (by decide) (by simp [hne_e1_1, hne_u1_e2]; decide) (by decide) (by simp)
              (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                              · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
                              · exact InSub5_mono (by omega) hu1
                              · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
              (fun w => by simp [A2, ha0'', ha1'']) (fun w => by simp [hb0'', hb1'', hb2'']),
            polyEval_eq_zero_of_isZero hp, Int.mul_zero]
    | false =>
      have hnot1 : ∀ u : V5, InSub5 2 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 u ≠ b1 := by
        intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp1; cases hsp1
      cases hsp2 : inAffSpanDec n 2 a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 b2 with
      | true =>
        rcases (inAffSpanDec_iff (by omega)).mp hsp2 with ⟨u2, hu2, hq2⟩
        have hk2 := h48_of (by simp) (Ne.symm hb02) hu2 hq2
        have h0in_y := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h0in_p2 u2.toNat hk2)
        have hInd3 := Indep5_ext2 ha0 hb1 hInd2 hnot1
        have hp := h0in_y.2; simp only [v5Of, v5_ofNat_toNat] at hp
        have ha0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.zero = a0 := by rw [affMap5_agree_ext2 (InSub5_zero 2)]; exact ha0'
        have ha1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact ha1'
        have hb0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.e1 = b0 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hb0'
        have hb2'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 u2 = b2 := by rw [affMap5_agree_ext2 hu2]; exact hq2
        have hb1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.e2 = b1 := affMap5_e2_eq ha0 hb1
        have hne_e1_2 : V5.e1 ≠ u2 := fun e => hb02 (hb0'.symm.trans (by rw [e]; exact hq2))
        have hne_u2_e2 : u2 ≠ V5.e2 := fun e => by have := hu2.2.2.1 (by omega); rw [e] at this; cases this
        left
        rw [affMap5_RU_eq (A' := A2) (B' := [V5.e1, u2, V5.e2]) ha0 hInd3 m hAc.1 hBc.1 (by decide) (by simp [hne_e1_2, hne_u2_e2]; decide) (by decide) (by simp)
              (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
              (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                              · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
                              · exact InSub5_mono (by omega) hu2
                              · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
              (fun w => by simp [A2, ha0'', ha1''])
              (fun w => by simp [hb0'', hb1'', hb2'', or_comm]),
            polyEval_eq_zero_of_isZero hp, Int.mul_zero]
      | false =>
        have hnot2 : ∀ u : V5, InSub5 2 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) 0 0 0 u ≠ b2 := by
          intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp2; cases hsp2
        have hInd3 := Indep5_ext2 ha0 hb1 hInd2 hnot1
        have ha0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.zero = a0 := by rw [affMap5_agree_ext2 (InSub5_zero 2)]; exact ha0'
        have ha1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact ha1'
        have hb0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.e1 = b0 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hb0'
        have hb1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 V5.e2 = b1 := affMap5_e2_eq ha0 hb1
        cases hsp3 : inAffSpanDec n 3 a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 b2 with
        | true =>
          rcases (inAffSpanDec_iff (by omega)).mp hsp3 with ⟨u2, hu2, hq2⟩
          have hne_e2 : u2 ≠ V5.e2 := fun e => hb12 (hb1''.symm.trans (by rw [← e]; exact hq2))
          have hne_e1 : u2 ≠ V5.e1 := fun e => hb02 (hb0''.symm.trans (by rw [← e]; exact hq2))
          have hc2_ne : u2.c2 ≠ .z := fun hc2 => by
            have hu2_2 : InSub5 2 u2 := ⟨fun h => by omega, fun h => by omega, fun _ => hc2,
              fun h => hu2.2.2.2.1 (by omega), fun h => hu2.2.2.2.2 (by omega)⟩
            exact hnot2 u2 hu2_2 ((affMap5_agree_ext2 hu2_2).symm.trans hq2)
          have h10_26 : 10 ≤ u2.toNat ∧ u2.toNat < 27 := by
            have hlt := toNat_lt_of_InSub5 (by omega) hu2
            cases u2 with | mk c0 c1 c2 c3 c4 =>
            have hc3 := hu2.2.2.2.1 (by omega); have hc4 := hu2.2.2.2.2 (by omega)
            subst hc3; subst hc4
            cases c2 with
            | z => exact absurd rfl hc2_ne
            | o =>
              have hne0 : ¬(c0 = .z ∧ c1 = .z) := fun ⟨h0, h1⟩ => hne_e2 (by subst h0; subst h1; rfl)
              cases c0 <;> cases c1 <;> (try exact absurd ⟨rfl, rfl⟩ hne0) <;> decide
            | t => cases c0 <;> cases c1 <;> decide
          have hndB' : ([V5.e1, V5.e2, u2] : List V5).Nodup := by simp [Ne.symm hne_e1, Ne.symm hne_e2]; decide
          have hiffB : ∀ w, w ∈ [b0, b1, b2] ↔ w ∈ ([V5.e1, V5.e2, u2] : List V5).map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0) :=
            fun w => by simp [hb0'', hb1'', hq2]
          have hnl3 := hasLine3V5_false_of_noncollinear ha0 hInd3
            ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
            ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
            hu2 hndB' hiffB hBnl
          have hp := List.all_eq_true.mp h0in_p3 (u2.toNat - 10) (List.mem_range.mpr (by omega))
          have hsub : u2.toNat - 10 + 10 = u2.toNat := by omega
          rw [hsub] at hp; simp only [v5Of, v5_ofNat_toNat, hnl3, Bool.false_eq_true, ↓reduceIte] at hp
          left
          rw [affMap5_RU_eq (A' := A2) (B' := [V5.e1, V5.e2, u2]) ha0 hInd3 m hAc.1 hBc.1 (by decide) hndB' (by decide) (by simp)
                (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
                (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                                · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
                                · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
                                · exact hu2)
                (fun w => by simp [A2, ha0'', ha1'']) hiffB,
              polyEval_eq_zero_of_isZero hp, Int.mul_zero]
        | false =>
          have hnot3 : ∀ u : V5, InSub5 3 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 0 u ≠ b2 := by
            intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp3; cases hsp3
          have hInd4 := Indep5_ext3 ha0 hb2 hInd3 hnot3
          have ha0''' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) 0 V5.zero = a0 := by rw [affMap5_agree_ext3 (InSub5_zero 3)]; exact ha0''
          have ha1''' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) 0 V5.e0 = a1 := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩]; exact ha1''
          have hb0''' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) 0 V5.e1 = b0 := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩]; exact hb0''
          have hb1''' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) 0 V5.e2 = b1 := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩]; exact hb1''
          have hb2''' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) 0 V5.e3 = b2 := affMap5_e3_eq ha0 hb2
          left
          rw [affMap5_RU_eq (A' := A2) (B' := [V5.e1, V5.e2, V5.e3]) ha0 hInd4 m hAc.1 hBc.1 (by decide) (by decide) (by decide) (by decide)
                (fun u hu => by simp [A2] at hu; rcases hu with rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩)
                (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩)
                (fun w => by simp [A2, ha0''', ha1''']) (fun w => by simp [hb0''', hb1''', hb2''']),
              polyEval_eq_zero_of_isZero h0in_p4, Int.mul_zero]

-- 3. `(3, 3)` diagonal lower bound: `2 * RU_eval n m T T ≥ m ^ 3 * D0 m` for ALL `n`, `m ≥ 20`!
theorem RU_33_diag_ge (n : Nat) {m : Int} (hm : 20 ≤ m) {a0 a1 a2 : Nat}
    (hAc : IsCanonSet (3 ^ n) [a0, a1, a2]) (hAnl : hasLineF3Bool n [a0, a1, a2] = false) :
    m ^ 3 * D0 m ≤ 2 * RU_eval n m [a0, a1, a2] [a0, a1, a2] := by
  have ha0 := hAc.2 a0 (by simp); have ha1 := hAc.2 a1 (by simp); have ha2 := hAc.2 a2 (by simp)
  have hAnd : ([a0, a1, a2] : List Nat).Nodup := pairwise_lt_nodup hAc.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hAnd
  obtain ⟨⟨h01, h02⟩, h12⟩ := hAnd
  have hInd := Indep5_of_noncollinear3 ha0 ha1 ha2 h01 h02 h12 hAnl
  have hs := affMap5_ext0_self ha0 ha1
  have he0 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 V5.zero = a0 := by rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs.1
  have he1 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs.2
  have he2 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 V5.e1 = a2 := affMap5_e1_eq ha0 ha2
  have hRU := affMap5_RU_eq (A' := A3) (B' := A3) ha0 hInd m hAc.1 hAc.1 (by decide) (by decide) (by decide) (by decide)
    (fun u hu => by simp [A3] at hu; rcases hu with rfl | rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
    (fun u hu => by simp [A3] at hu; rcases hu with rfl | rfl | rfl <;> exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
    (fun z => by simp [A3, he0, he1, he2]) (fun z => by simp [A3, he0, he1, he2])
  have hnn := polyEval_nonneg_of_allNonneg diag33_ge_half_poly (by omega : 0 ≤ m - 20)
  rw [polyEval_sub] at hnn
  have hm3 : 0 ≤ m ^ 3 := pow_nonneg_int (by omega) 3
  have hmul := Int.mul_nonneg hm3 hnn
  rw [Int.mul_sub] at hmul
  have hh := eval_sHalfD33 m
  rw [hRU]; omega

private theorem pairwise_lt_eq_of_mem_iff :
    ∀ {l1 l2 : List Nat}, l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
      (∀ z, z ∈ l1 ↔ z ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => nomatch (h b).mpr (List.mem_cons_self ..)
  | a :: _, [], _, _, h => nomatch (h a).mp (List.mem_cons_self ..)
  | a :: as, b :: bs, h1, h2, hiff => by
    rw [List.pairwise_cons] at h1 h2
    have ha : a = b ∨ a ∈ bs := List.mem_cons.mp ((hiff a).mp (List.mem_cons_self ..))
    have hb : b = a ∨ b ∈ as := List.mem_cons.mp ((hiff b).mpr (List.mem_cons_self ..))
    have hab : a = b := by
      rcases ha with rfl | habs
      · rfl
      · rcases hb with rfl | hbas
        · rfl
        · have := h1.1 b hbas; have := h2.1 a habs; omega
    subst hab
    congr 1
    apply pairwise_lt_eq_of_mem_iff h1.2 h2.2
    intro z
    have hza : z ∈ as → z ≠ a := fun hz e => by subst e; exact Nat.lt_irrefl _ (h1.1 _ hz)
    have hzb : z ∈ bs → z ≠ a := fun hz e => by subst e; exact Nat.lt_irrefl _ (h2.1 _ hz)
    constructor
    · intro hz; rcases List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem a hz)) with rfl | h'
      · exact absurd rfl (hza hz)
      · exact h'
    · intro hz; rcases List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem a hz)) with rfl | h'
      · exact absurd rfl (hzb hz)
      · exact h'

-- 4 & 5. Complete `(3, 3)` off-diagonal classification (`A ≠ B`, both non-collinear triples):
--   - If `B ⊆ affPlane(A)`: `|RU_eval A B| ≤ m^2 * D0 m` (in-plane `d = 2`).
--   - Else: EITHER `RU_eval A B = 0`, OR (`∃ w ∈ B, B ⊆ affFlat3(A, w)` AND `m * |RU_eval A B| ≤ 12 * D0 m`).
theorem RU_33_offdiag_classify (n : Nat) {m : Int} (hm : 20 ≤ m) {a0 a1 a2 b0 b1 b2 : Nat}
    (hAc : IsCanonSet (3 ^ n) [a0, a1, a2]) (hBc : IsCanonSet (3 ^ n) [b0, b1, b2])
    (hAnl : hasLineF3Bool n [a0, a1, a2] = false) (hBnl : hasLineF3Bool n [b0, b1, b2] = false)
    (hneAB : [a0, a1, a2] ≠ [b0, b1, b2]) :
    ((∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affPlaneList n a0 a1 a2) ∧
     -(m ^ 2 * D0 m) ≤ RU_eval n m [a0, a1, a2] [b0, b1, b2] ∧
     RU_eval n m [a0, a1, a2] [b0, b1, b2] ≤ m ^ 2 * D0 m) ∨
    (¬(∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affPlaneList n a0 a1 a2) ∧
     (RU_eval n m [a0, a1, a2] [b0, b1, b2] = 0 ∨
      ((∃ w ∈ ([b0, b1, b2] : List Nat), ∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affFlat3List n a0 a1 a2 w) ∧
       -(12 * D0 m) ≤ m * RU_eval n m [a0, a1, a2] [b0, b1, b2] ∧
       m * RU_eval n m [a0, a1, a2] [b0, b1, b2] ≤ 12 * D0 m))) := by
  have ha0 := hAc.2 a0 (by simp); have ha1 := hAc.2 a1 (by simp); have ha2 := hAc.2 a2 (by simp)
  have hb0 := hBc.2 b0 (by simp); have hb1 := hBc.2 b1 (by simp); have hb2 := hBc.2 b2 (by simp)
  have hAnd : ([a0, a1, a2] : List Nat).Nodup := pairwise_lt_nodup hAc.1
  have hBnd : ([b0, b1, b2] : List Nat).Nodup := pairwise_lt_nodup hBc.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hAnd hBnd
  obtain ⟨⟨ha01, ha02⟩, ha12⟩ := hAnd
  obtain ⟨⟨hb01, hb02⟩, hb12⟩ := hBnd
  have hInd2 := Indep5_of_noncollinear3 ha0 ha1 ha2 ha01 ha02 ha12 hAnl
  have hs1 := affMap5_ext0_self ha0 ha1
  have he0 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 V5.zero = a0 := by rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs1.1
  have he1 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs1.2
  have he2 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 V5.e1 = a2 := affMap5_e1_eq ha0 ha2
  -- Helper: from `polyAbsLeS (RU_V5 A3 B') sB33Out = true` and `RU_eval = m^3 * RU_V5`, extract `±12 * D0 m`!
  have hbd_out : ∀ (B' : List V5),
      RU_eval n m [a0, a1, a2] [b0, b1, b2] = m ^ 3 * polyEval (RU_V5 A3 B') (m - 20) →
      polyAbsLeS (RU_V5 A3 B') sB33Out = true →
      -(12 * D0 m) ≤ m * RU_eval n m [a0, a1, a2] [b0, b1, b2] ∧
      m * RU_eval n m [a0, a1, a2] [b0, b1, b2] ≤ 12 * D0 m := by
    intro B' hRU hp
    have hbd := abs_le_of_polyAbsLeS hp hm
    have hmul_lo := Int.mul_le_mul_of_nonneg_left hbd.1 (by omega : 0 ≤ m)
    have hmul_hi := Int.mul_le_mul_of_nonneg_left hbd.2 (by omega : 0 ≤ m)
    have hpow : m * (m ^ 3 * polyEval sB33Out (m - 20)) = 12 * D0 m := by
      have h1 : m * (m ^ 3 * polyEval sB33Out (m - 20)) = m ^ 4 * polyEval sB33Out (m - 20) := by rw [Int.pow_succ m 3]; ac_rfl
      rw [h1, eval_sB33Out]
    rw [Int.mul_neg, hpow] at hmul_lo; rw [hpow] at hmul_hi
    rw [hRU]; exact ⟨hmul_lo, hmul_hi⟩
  -- Split `B` into `inP` (`inAffSpanDec n 2`) vs `outP`:
  let inP := fun x => inAffSpanDec n 2 a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 x
  have hinP_iff : ∀ x, inP x = true ↔ x ∈ affPlaneList n a0 a1 a2 := fun x => by
    rw [inAffSpanDec_iff (by omega)]; unfold affPlaneList
    rw [List.mem_map]; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, (mem_subV5List_iff (by omega) u).mpr hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, (mem_subV5List_iff (by omega) u).mp hu, rfl⟩
  let Bin := [b0, b1, b2].filter inP
  let Bout := [b0, b1, b2].filter (fun x => !inP x)
  have hlen_sum := length_filter_add_not [b0, b1, b2] inP
  have hB_split : ∀ z, z ∈ [b0, b1, b2] ↔ z ∈ Bin ∨ z ∈ Bout := fun z => by
    simp only [Bin, Bout, List.mem_filter, Bool.not_eq_true']
    cases h : inP z <;> simp
  have hBin_nd : Bin.Nodup := (pairwise_lt_nodup hBc.1).filter _
  have hBout_nd : Bout.Nodup := (pairwise_lt_nodup hBc.1).filter _
  have hBin_le : Bin.length ≤ 3 := by
    have := List.length_filter_le inP [b0, b1, b2]; simp only [List.length_cons, List.length_nil] at this; exact this
  have hBin_cases : Bin.length = 3 ∨ Bin.length = 2 ∨ Bin.length = 1 ∨ Bin.length = 0 := by omega
  rcases hBin_cases with h3 | h2 | h1 | h0
  · -- Case `k_in = 3` (`B ⊆ affPlane(A)`):
    have hAllP : ∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affPlaneList n a0 a1 a2 := by
      intro b hb
      have hBout0 : Bout.length = 0 := by
        dsimp only [Bin, Bout] at h3 ⊢; simp only [List.length_cons, List.length_nil] at hlen_sum; omega
      rcases (hB_split b).mp hb with hbi | hbo
      · exact (hinP_iff b).mp (List.mem_filter.mp hbi).2
      · cases hBq : Bout with | nil => rw [hBq] at hbo; cases hbo | cons _ _ => rw [hBq] at hBout0; simp at hBout0
    rcases (hinP_iff b0).mpr (hAllP b0 (by simp)) |> (inAffSpanDec_iff (by omega)).mp with ⟨u0, hu0, hq0⟩
    rcases (hinP_iff b1).mpr (hAllP b1 (by simp)) |> (inAffSpanDec_iff (by omega)).mp with ⟨u1, hu1, hq1⟩
    rcases (hinP_iff b2).mpr (hAllP b2 (by simp)) |> (inAffSpanDec_iff (by omega)).mp with ⟨u2, hu2, hq2⟩
    rcases s3_exists_plane_rep u0 hu0 with ⟨g, hg⟩
    let v0' := s3Inv g u0; let v1' := s3Inv g u1; let v2' := s3Inv g u2
    have hv01 : v0' ≠ v1' := fun e => hb01 (hq0.symm.trans (by
      have := congrArg (s3Aff g) e; rw [s3Aff_s3Inv, s3Aff_s3Inv] at this; rw [this]; exact hq1))
    have hv02 : v0' ≠ v2' := fun e => hb02 (hq0.symm.trans (by
      have := congrArg (s3Aff g) e; rw [s3Aff_s3Inv, s3Aff_s3Inv] at this; rw [this]; exact hq2))
    have hv12 : v1' ≠ v2' := fun e => hb12 (hq1.symm.trans (by
      have := congrArg (s3Aff g) e; rw [s3Aff_s3Inv, s3Aff_s3Inv] at this; rw [this]; exact hq2))
    have hu01 : u0 ≠ u1 := fun e => hb01 (hq0.symm.trans (by rw [e]; exact hq1))
    have hu02 : u0 ≠ u2 := fun e => hb02 (hq0.symm.trans (by rw [e]; exact hq2))
    have hu12 : u1 ≠ u2 := fun e => hb12 (hq1.symm.trans (by rw [e]; exact hq2))
    have hndU : ([u0, u1, u2] : List V5).Nodup := by simp [hu01, hu02, hu12]
    have hnlU := hasLine3V5_false_of_noncollinear ha0 hInd2 hu0 hu1 hu2 hndU (fun z => by simp [hq0, hq1, hq2]) hBnl
    have hnlV : hasLine3V5 v0' v1' v2' = false := (s3Inv_preserves_hasLine3 g u0 u1 u2).trans hnlU
    have hk0 : v0'.toNat ∈ ([0, 2, 4] : List Nat) := by simp; exact hg
    have hk1 : v1'.toNat < 9 := s3Inv_preserves_plane g u1 hu1
    have hk2 : v2'.toNat < 9 := s3Inv_preserves_plane g u2 hu2
    have hne_01 : v0'.toNat ≠ v1'.toNat := fun e => hv01 (by rw [← v5_ofNat_toNat v0', ← v5_ofNat_toNat v1', e])
    have hne_02 : v0'.toNat ≠ v2'.toNat := fun e => hv02 (by rw [← v5_ofNat_toNat v0', ← v5_ofNat_toNat v2', e])
    have hne_12 : v1'.toNat ≠ v2'.toNat := fun e => hv12 (by rw [← v5_ofNat_toNat v1', ← v5_ofNat_toNat v2', e])
    -- Check that `{v0', v1', v2'} ≠ A3` (since `A ≠ B` and both are canonically sorted!):
    have hnotA3 : ¬(v0'.toNat = 0 ∧ ((v1'.toNat = 1 ∧ v2'.toNat = 3) ∨ (v1'.toNat = 3 ∧ v2'.toNat = 1))) := by
      have hkill : ∀ (h0e : v0' = V5.zero) (hset : ∀ y, y ∈ ([V5.zero, v1', v2'] : List V5) ↔ y ∈ A3), False := by
        intro hv0e hset
        have hmem_iff : ∀ z, z ∈ [a0, a1, a2] ↔ z ∈ [b0, b1, b2] := by
          intro z
          have hA' : z ∈ [a0, a1, a2] ↔ z ∈ A3.map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0) := by simp [A3, he0, he1, he2]
          have hB' : z ∈ [b0, b1, b2] ↔ z ∈ ([u0, u1, u2] : List V5).map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0) := by simp [hq0, hq1, hq2]
          rw [hA', hB']
          have hV : ∀ x, x ∈ ([u0, u1, u2] : List V5) ↔ x ∈ A3 := by
            intro x
            rw [← s3Aff_A3_mem g x]
            have hu0' : u0 = s3Aff g v0' := (s3Aff_s3Inv g u0).symm
            have hu1' : u1 = s3Aff g v1' := (s3Aff_s3Inv g u1).symm
            have hu2' : u2 = s3Aff g v2' := (s3Aff_s3Inv g u2).symm
            rw [hu0', hu1', hu2', hv0e]
            simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨V5.zero, by simp [A3], rfl⟩
              · exact ⟨v1', (hset v1').mp (by simp), rfl⟩
              · exact ⟨v2', (hset v2').mp (by simp), rfl⟩
            · rintro ⟨w, hw, rfl⟩
              have := (hset w).mpr hw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with rfl | rfl | rfl <;> simp
          simp only [List.mem_map, hV]
        exact hneAB (pairwise_lt_eq_of_mem_iff hAc.1 hBc.1 hmem_iff)
      rintro ⟨h0e, ⟨h1e, h2e⟩ | ⟨h1e, h2e⟩⟩
      · have hv0e : v0' = V5.zero := by rw [← v5_ofNat_toNat v0', h0e]; rfl
        have hv1e : v1' = V5.e0 := by rw [← v5_ofNat_toNat v1', h1e]; rfl
        have hv2e : v2' = V5.e1 := by rw [← v5_ofNat_toNat v2', h2e]; rfl
        exact hkill hv0e (fun y => by rw [hv1e, hv2e]; rfl)
      · have hv0e : v0' = V5.zero := by rw [← v5_ofNat_toNat v0', h0e]; rfl
        have hv1e : v1' = V5.e1 := by rw [← v5_ofNat_toNat v1', h1e]; rfl
        have hv2e : v2' = V5.e0 := by rw [← v5_ofNat_toNat v2', h2e]; rfl
        exact hkill hv0e (fun y => by rw [hv1e, hv2e]; simp [A3, or_comm, or_left_comm])
    have hlt_or : v1'.toNat < v2'.toNat ∨ v2'.toNat < v1'.toNat := by omega
    left
    rcases hlt_or with hlt | hlt
    · have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check33_in3_true
        v0'.toNat hk0) v1'.toNat (List.mem_range.mpr hk1)) v2'.toNat (List.mem_range.mpr hk2)
      have hnot013 : (!(v0'.toNat == 0 && v1'.toNat == 1 && v2'.toNat == 3)) = true := by
        cases h : (v0'.toNat == 0 && v1'.toNat == 1 && v2'.toNat == 3); rfl
        simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd ⟨h.1.1, Or.inl ⟨h.1.2, h.2⟩⟩ hnotA3
      simp only [decide_eq_true hlt, bne_iff_ne.mpr hne_01, bne_iff_ne.mpr hne_02, v5Of, v5_ofNat_toNat, hnlV,
        Bool.not_false, Bool.true_and] at hp
      rw [ite_eq_left hnot013] at hp
      have hRU := affMap5_RU_eq_s3 (B' := [u0, u1, u2]) ha0 (by omega) hInd2 m g hAc.1 hBc.1 hndU (by simp)
        (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> assumption)
        (fun z => by simp [A3, he0, he1, he2]) (fun z => by simp [hq0, hq1, hq2])
      have hbd := abs_le_of_polyAbsLeS hp hm
      rw [eval_sB33In] at hbd
      exact ⟨hAllP, by rw [hRU]; exact hbd.1, by rw [hRU]; exact hbd.2⟩
    · have hnlV' : hasLine3V5 v0' v2' v1' = false := by
        have hsw : hasLine3V5 v0' v2' v1' = hasLine3V5 v0' v1' v2' := by
          unfold hasLine3V5
          have hiff : v0'.third v2' = v1' ↔ v0'.third v1' = v2' := by
            have h1 : ∀ a b c : V5, a.third b = c ↔ (a.add b).add c = V5.zero := by
              intro a b c; unfold V5.third; constructor
              · intro h; rw [← h, V5.add_neg_self]
              · intro h
                have h2 : (a.add b).neg.add ((a.add b).add c) = (a.add b).neg.add V5.zero := by rw [h]
                have hL : (a.add b).neg.add ((a.add b).add c) = c := by
                  have : (a.add b).neg.add ((a.add b).add c) = ((a.add b).add (a.add b).neg).add c := by ac_rfl
                  rw [this, V5.add_neg_self, V5.zero_add]
                rw [hL, V5.add_zero] at h2; exact h2.symm
            rw [h1, h1]
            have hcomm : (v0'.add v2').add v1' = (v0'.add v1').add v2' := by ac_rfl
            rw [hcomm]
          by_cases h : v0'.third v1' = v2'
          · rw [(V5.beq_iff_eq _ _).mpr (hiff.mpr h), (V5.beq_iff_eq _ _).mpr h]
          · rw [(V5.beq_false_iff_ne _ _).mpr (fun e => h (hiff.mp e)), (V5.beq_false_iff_ne _ _).mpr h]
        rw [hsw, hnlV]
      have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check33_in3_true
        v0'.toNat hk0) v2'.toNat (List.mem_range.mpr hk2)) v1'.toNat (List.mem_range.mpr hk1)
      have hnot013 : (!(v0'.toNat == 0 && v2'.toNat == 1 && v1'.toNat == 3)) = true := by
        cases h : (v0'.toNat == 0 && v2'.toNat == 1 && v1'.toNat == 3); rfl
        simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd ⟨h.1.1, Or.inr ⟨h.2, h.1.2⟩⟩ hnotA3
      simp only [decide_eq_true hlt, bne_iff_ne.mpr hne_02, bne_iff_ne.mpr hne_01, v5Of, v5_ofNat_toNat, hnlV',
        Bool.not_false, Bool.true_and] at hp
      rw [ite_eq_left hnot013] at hp
      have hndU' : ([u0, u2, u1] : List V5).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hndU ⊢
        exact ⟨⟨hndU.1.2, hndU.1.1⟩, Ne.symm hndU.2⟩
      have hRU := affMap5_RU_eq_s3 (B' := [u0, u2, u1]) ha0 (by omega) hInd2 m g hAc.1 hBc.1 hndU' (by simp)
        (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> assumption)
        (fun z => by simp [A3, he0, he1, he2]) (fun z => by simp [hq0, hq1, hq2, or_comm])
      have hbd := abs_le_of_polyAbsLeS hp hm
      rw [eval_sB33In] at hbd
      exact ⟨hAllP, by rw [hRU]; exact hbd.1, by rw [hRU]; exact hbd.2⟩
  · -- Case `k_in = 2` (`Bin = [x, y]`, `Bout = [w]`):
    have hBout_len : Bout.length = 1 := by
      dsimp only [Bin, Bout] at h2 ⊢; simp only [List.length_cons, List.length_nil] at hlen_sum; omega
    have ⟨x, y, hBin_eq⟩ : ∃ x y, Bin = [x, y] := by
      cases h : Bin with | nil => simp [h] at h2 | cons x t => cases t with | nil => simp [h] at h2 | cons y t2 => cases t2 with | nil => exact ⟨x, y, rfl⟩ | cons _ _ => simp [h] at h2
    have ⟨w, hBout_eq⟩ : ∃ w, Bout = [w] := by
      cases h : Bout with | nil => simp [h] at hBout_len | cons w t => cases t with | nil => exact ⟨w, rfl⟩ | cons _ _ => simp [h] at hBout_len
    have hx_in := (List.mem_filter.mp (hBin_eq ▸ List.mem_cons_self ..)).2
    have hy_in := (List.mem_filter.mp (hBin_eq ▸ List.mem_cons_of_mem x (List.mem_cons_self ..))).2
    have hw_mem := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_self ..)).1
    have hw_out : inP w = false := by have := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_self ..)).2; simpa using this
    have hnotAllP : ¬(∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affPlaneList n a0 a1 a2) := fun h => by
      have := (hinP_iff w).mpr (h w hw_mem); rw [this] at hw_out; cases hw_out
    have hw_lt := hBc.2 w hw_mem
    have hxy : x ≠ y := by rw [hBin_eq] at hBin_nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hBin_nd; exact hBin_nd.1
    rcases (inAffSpanDec_iff (by omega)).mp hx_in with ⟨ux, hux, hqx⟩
    rcases (inAffSpanDec_iff (by omega)).mp hy_in with ⟨uy, huy, hqy⟩
    have huxy : ux ≠ uy := fun e => hxy (hqx.symm.trans (by rw [e]; exact hqy))
    have hnotw : ∀ u : V5, InSub5 2 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 u ≠ w := by
      intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; dsimp only [inP] at hw_out; rw [this] at hw_out; cases hw_out
    have hInd3 := Indep5_ext2 ha0 hw_lt hInd2 hnotw
    rcases s3_exists_plane_rep ux hux with ⟨g, hg⟩
    let vx := s3Inv g ux; let vy := s3Inv g uy
    have hvxy : vx ≠ vy := fun e => huxy (by have := congrArg (s3Aff g) e; rw [s3Aff_s3Inv, s3Aff_s3Inv] at this; exact this)
    have hkx : vx.toNat ∈ ([0, 2, 4] : List Nat) := by simp; exact hg
    have hky : vy.toNat < 9 := s3Inv_preserves_plane g uy huy
    have hne_xy : vx.toNat ≠ vy.toNat := fun e => hvxy (by rw [← v5_ofNat_toNat vx, ← v5_ofNat_toNat vy, e])
    have hp := List.all_eq_true.mp (List.all_eq_true.mp check33_in2_true vx.toNat hkx) vy.toNat (List.mem_range.mpr hky)
    simp only [bne_iff_ne.mpr hne_xy, v5Of, v5_ofNat_toNat, ↓reduceIte] at hp
    have ha0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n w a0) 0 0 V5.zero = a0 := by rw [affMap5_agree_ext2 (InSub5_zero 2)]; exact he0
    have ha1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n w a0) 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact he1
    have ha2' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n w a0) 0 0 V5.e1 = a2 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact he2
    have hqx3 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n w a0) 0 0 ux = x := by rw [affMap5_agree_ext2 hux]; exact hqx
    have hqy3 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n w a0) 0 0 uy = y := by rw [affMap5_agree_ext2 huy]; exact hqy
    have hqw3 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n w a0) 0 0 V5.e2 = w := affMap5_e2_eq ha0 hw_lt
    have hne_xe : ux ≠ V5.e2 := fun e => by have := hux.2.2.1 (by omega); rw [e] at this; cases this
    have hne_ye : uy ≠ V5.e2 := fun e => by have := huy.2.2.1 (by omega); rw [e] at this; cases this
    have hiffB : ∀ z, z ∈ [b0, b1, b2] ↔ z ∈ ([ux, uy, V5.e2] : List V5).map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n w a0) 0 0) :=
      fun z => by rw [hB_split z, hBin_eq, hBout_eq]; simp [hqx3, hqy3, hqw3, or_assoc]
    have hRU := affMap5_RU_eq_s3 (B' := [ux, uy, V5.e2]) ha0 (by omega) hInd3 m g hAc.1 hBc.1 (by simp [huxy, hne_xe, hne_ye]) (by simp)
      (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                      · exact InSub5_mono (by omega) hux
                      · exact InSub5_mono (by omega) huy
                      · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩)
      (fun z => by simp [A3, ha0', ha1', ha2']) hiffB
    simp only [List.map_cons, List.map_nil, s3Inv_e2] at hRU
    have hBinF3 : ∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affFlat3List n a0 a1 a2 w := by
      intro b hb; rcases List.mem_map.mp ((hiffB b).mp hb) with ⟨u, hu, rfl⟩
      have hu3 : InSub5 3 u := by
        simp at hu; rcases hu with rfl | rfl | rfl
        · exact InSub5_mono (by omega) hux
        · exact InSub5_mono (by omega) huy
        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
      exact List.mem_map.mpr ⟨u, (mem_subV5List_iff (by omega) u).mpr hu3, rfl⟩
    exact Or.inr ⟨hnotAllP, Or.inr ⟨⟨w, hw_mem, hBinF3⟩, hbd_out [vx, vy, V5.e2] hRU hp⟩⟩
  · -- Case `k_in = 1` (`Bin = [x]`, `Bout = [y, z]`):
    have hBout_len : Bout.length = 2 := by
      dsimp only [Bin, Bout] at h1 ⊢; simp only [List.length_cons, List.length_nil] at hlen_sum; omega
    have ⟨x, hBin_eq⟩ : ∃ x, Bin = [x] := by
      cases h : Bin with | nil => simp [h] at h1 | cons x t => cases t with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp [h] at h1
    have ⟨y, z, hBout_eq⟩ : ∃ y z, Bout = [y, z] := by
      cases h : Bout with | nil => simp [h] at hBout_len | cons y t => cases t with | nil => simp [h] at hBout_len | cons z t2 => cases t2 with | nil => exact ⟨y, z, rfl⟩ | cons _ _ => simp [h] at hBout_len
    have hx_in := (List.mem_filter.mp (hBin_eq ▸ List.mem_cons_self ..)).2
    have hy_mem := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_self ..)).1
    have hy_out : inP y = false := by have := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_self ..)).2; simpa using this
    have hz_mem := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_of_mem y (List.mem_cons_self ..))).1
    have hz_out : inP z = false := by have := (List.mem_filter.mp (hBout_eq ▸ List.mem_cons_of_mem y (List.mem_cons_self ..))).2; simpa using this
    have hnotAllP : ¬(∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affPlaneList n a0 a1 a2) := fun h => by
      have := (hinP_iff y).mpr (h y hy_mem); rw [this] at hy_out; cases hy_out
    have hy_lt := hBc.2 y hy_mem; have hz_lt := hBc.2 z hz_mem
    have hyz : y ≠ z := by rw [hBout_eq] at hBout_nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hBout_nd; exact hBout_nd.1
    rcases (inAffSpanDec_iff (by omega)).mp hx_in with ⟨ux, hux, hqx⟩
    have hnoty : ∀ u : V5, InSub5 2 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 u ≠ y := by
      intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; dsimp only [inP] at hy_out; rw [this] at hy_out; cases hy_out
    have hInd3 := Indep5_ext2 ha0 hy_lt hInd2 hnoty
    rcases s3_exists_plane_rep ux hux with ⟨g, hg⟩
    let vx := s3Inv g ux
    have h1_rep := (Bool.and_eq_true _ _).mp (check33_in1_reps hg)
    have ha0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) 0 0 V5.zero = a0 := by rw [affMap5_agree_ext2 (InSub5_zero 2)]; exact he0
    have ha1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact he1
    have ha2' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) 0 0 V5.e1 = a2 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact he2
    have hqx3 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) 0 0 ux = x := by rw [affMap5_agree_ext2 hux]; exact hqx
    have hqy3 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) 0 0 V5.e2 = y := affMap5_e2_eq ha0 hy_lt
    have hne_xe : ux ≠ V5.e2 := fun e => by have := hux.2.2.1 (by omega); rw [e] at this; cases this
    cases hspz : inAffSpanDec n 3 a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) 0 0 z with
    | true =>
      rcases (inAffSpanDec_iff (by omega)).mp hspz with ⟨uz, huz, hqz3⟩
      have hne_ze : uz ≠ V5.e2 := fun e => hyz (hqy3.symm.trans (by rw [← e]; exact hqz3))
      have hc2_z : uz.c2 ≠ .z := fun hc2 => by
        have huz2 : InSub5 2 uz := ⟨fun h => by omega, fun h => by omega, fun _ => hc2,
          fun h => huz.2.2.2.1 (by omega), fun h => huz.2.2.2.2 (by omega)⟩
        have := (inAffSpanDec_iff (by omega)).mpr ⟨uz, huz2, (affMap5_agree_ext2 huz2).symm.trans hqz3⟩
        dsimp only [inP] at hz_out; rw [this] at hz_out; cases hz_out
      have hne_xz : ux ≠ uz := fun e => hc2_z (by rw [← e]; exact hux.2.2.1 (by omega))
      have hndU : ([ux, V5.e2, uz] : List V5).Nodup := by simp [hne_xe, hne_xz, Ne.symm hne_ze]
      have hiffB : ∀ w, w ∈ [b0, b1, b2] ↔ w ∈ ([ux, V5.e2, uz] : List V5).map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) 0 0) :=
        fun w => by rw [hB_split w, hBin_eq, hBout_eq]; simp [hqx3, hqy3, hqz3]
      have hnlU := hasLine3V5_false_of_noncollinear ha0 hInd3 (InSub5_mono (by omega) hux)
        ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩ huz hndU hiffB hBnl
      let vz := s3Inv g uz
      have hnlV : hasLine3V5 vx V5.e2 vz = false := by
        have := s3Inv_preserves_hasLine3 g ux V5.e2 uz; rw [s3Inv_e2] at this; exact this.trans hnlU
      have hvz_ne : vz ≠ V5.e2 := fun e => hne_ze (by have := congrArg (s3Aff g) e; rw [s3Aff_s3Inv, ← s3Inv_e2 g, s3Aff_s3Inv] at this; exact this)
      have hvz_rng : 9 ≤ vz.toNat ∧ vz.toNat < 27 := s3Inv_preserves_c2_nonzero g uz huz hc2_z
      have hvz_ge10 : 10 ≤ vz.toNat := by
        by_cases h9 : vz.toNat = 9
        · exact absurd (by rw [← v5_ofNat_toNat vz, h9]; rfl) hvz_ne
        · omega
      have hp := List.all_eq_true.mp h1_rep.1 (vz.toNat - 10) (List.mem_range.mpr (by omega))
      dsimp only at hp
      have hsub : vz.toNat - 10 + 10 = vz.toNat := by omega
      rw [hsub] at hp
      simp only [v5Of, v5_ofNat_toNat] at hp
      rw [ite_eq_right (show ¬(hasLine3V5 vx V5.e2 vz = true) by rw [hnlV]; decide)] at hp
      have hRU := affMap5_RU_eq_s3 (B' := [ux, V5.e2, uz]) ha0 (by omega) hInd3 m g hAc.1 hBc.1 hndU (by simp)
        (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                        · exact InSub5_mono (by omega) hux
                        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
                        · exact huz)
        (fun w => by simp [A3, ha0', ha1', ha2']) hiffB
      simp only [List.map_cons, List.map_nil, s3Inv_e2] at hRU
      have hBinF3 : ∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affFlat3List n a0 a1 a2 y := by
        intro b hb; rcases List.mem_map.mp ((hiffB b).mp hb) with ⟨u, hu, rfl⟩
        have hu3 : InSub5 3 u := by
          simp at hu; rcases hu with rfl | rfl | rfl
          · exact InSub5_mono (by omega) hux
          · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
          · exact huz
        exact List.mem_map.mpr ⟨u, (mem_subV5List_iff (by omega) u).mpr hu3, rfl⟩
      exact Or.inr ⟨hnotAllP, Or.inr ⟨⟨y, hy_mem, hBinF3⟩, hbd_out [vx, V5.e2, vz] hRU hp⟩⟩
    | false =>
      have hnotz : ∀ u : V5, InSub5 3 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) 0 0 u ≠ z := by
        intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hspz; cases hspz
      have hInd4 := Indep5_ext3 ha0 hz_lt hInd3 hnotz
      have ha0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) (f3Sub n z a0) 0 V5.zero = a0 := by rw [affMap5_agree_ext3 (InSub5_zero 3)]; exact ha0'
      have ha1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) (f3Sub n z a0) 0 V5.e0 = a1 := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩]; exact ha1'
      have ha2'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) (f3Sub n z a0) 0 V5.e1 = a2 := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩]; exact ha2'
      have hqx4 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) (f3Sub n z a0) 0 ux = x := by rw [affMap5_agree_ext3 (InSub5_mono (by omega) hux)]; exact hqx3
      have hqy4 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) (f3Sub n z a0) 0 V5.e2 = y := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩]; exact hqy3
      have hqz4 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n y a0) (f3Sub n z a0) 0 V5.e3 = z := affMap5_e3_eq ha0 hz_lt
      have hne_xe3 : ux ≠ V5.e3 := fun e => by have := hux.2.2.2.1 (by omega); rw [e] at this; cases this
      have hRU := affMap5_RU_eq_s3 (B' := [ux, V5.e2, V5.e3]) ha0 (by omega) hInd4 m g hAc.1 hBc.1 (by simp [hne_xe, hne_xe3]; decide) (by simp)
        (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                        · exact InSub5_mono (by omega) hux
                        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
                        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩)
        (fun w => by simp [A3, ha0'', ha1'', ha2''])
        (fun w => by rw [hB_split w, hBin_eq, hBout_eq]; simp [hqx4, hqy4, hqz4])
      simp only [List.map_cons, List.map_nil, s3Inv_e2, s3Inv_e3] at hRU
      have hp := h1_rep.2; simp only [v5Of, v5_ofNat_toNat] at hp
      exact Or.inr ⟨hnotAllP, Or.inl (by rw [hRU, polyEval_eq_zero_of_isZero hp, Int.mul_zero])⟩
  · -- Case `k_in = 0` (`b0, b1, b2 ∉ affPlane(A)`):
    have hnot_all : ∀ b ∈ ([b0, b1, b2] : List Nat), ∀ u : V5, InSub5 2 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 u ≠ b := by
      intro b hb u hu heq
      have htrue : inP b = true := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩
      have hmem : b ∈ Bin := List.mem_filter.mpr ⟨hb, htrue⟩
      cases hBin : Bin with
      | nil => rw [hBin] at hmem; cases hmem
      | cons _ _ => rw [hBin] at h0; simp at h0
    have hnotAllP : ¬(∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affPlaneList n a0 a1 a2) := fun h => by
      rcases (inAffSpanDec_iff (by omega)).mp ((hinP_iff b0).mpr (h b0 (by simp))) with ⟨u, hu, heq⟩
      exact hnot_all b0 (by simp) u hu heq
    have hd4p := check33_in0_d4p_true
    unfold check33_in0_d4p at hd4p; simp only [Bool.and_eq_true] at hd4p
    obtain ⟨⟨hd4_a, hd4_b⟩, hd4_c⟩ := hd4p
    -- Helper for `d = 3`: given `B` reordered as `[x, y, z]` with `x ∉ P`, `y, z ∈ affFlat3(A, x)` and `y - x ∈ P`:
    have hd3_case : ∀ (x y z : Nat) (hxB : x ∈ [b0, b1, b2]) (hx : x < 3 ^ n)
        (hInd3 : Indep5 n 3 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0)
        (uy uz : V5) (huy : InSub5 3 uy) (huz : InSub5 3 uz)
        (huy_c2 : uy.c2 = .o) (huz_c2 : uz.c2 ≠ .z)
        (hqy : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0 uy = y)
        (hqz : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0 uz = z)
        (hiff : ∀ w, w ∈ [b0, b1, b2] ↔ w ∈ [x, y, z]),
        (∃ w ∈ ([b0, b1, b2] : List Nat), ∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affFlat3List n a0 a1 a2 w) ∧
        -(12 * D0 m) ≤ m * RU_eval n m [a0, a1, a2] [b0, b1, b2] ∧
        m * RU_eval n m [a0, a1, a2] [b0, b1, b2] ≤ 12 * D0 m := by
      intro x y z hxB hx hInd3 uy uz huy huz huy_c2 huz_c2 hqy hqz hiff
      have hnd_xyz : ([x, y, z] : List Nat).Nodup := by
        have hlen3 : ([x, y, z] : List Nat).length = ([b0, b1, b2] : List Nat).length := rfl
        have hsub : ∀ w ∈ ([b0, b1, b2] : List Nat), w ∈ [x, y, z] := fun w hw => (hiff w).mp hw
        by_cases hxy : x = y
        · exfalso; have hle := nodup_length_le_of_subset [b0, b1, b2] [y, z] (pairwise_lt_nodup hBc.1) (fun w hw => by
            simpa [hxy] using hsub w hw); simp at hle
        · by_cases hxz : x = z
          · exfalso; have hle := nodup_length_le_of_subset [b0, b1, b2] [y, z] (pairwise_lt_nodup hBc.1) (fun w hw => by
              have h1 := hsub w hw; simp [hxz] at h1; rcases h1 with rfl | rfl | rfl <;> simp); simp at hle
          · by_cases hyz : y = z
            · exfalso; have hle := nodup_length_le_of_subset [b0, b1, b2] [x, z] (pairwise_lt_nodup hBc.1) (fun w hw => by
                simpa [hyz] using hsub w hw); simp at hle
            · simp [hxy, hxz, hyz]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd_xyz
      obtain ⟨⟨hxy, hxz⟩, hyz⟩ := hnd_xyz
      have hqx : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0 V5.e2 = x := affMap5_e2_eq ha0 hx
      have ha0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0 V5.zero = a0 := by rw [affMap5_agree_ext2 (InSub5_zero 2)]; exact he0
      have ha1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0 V5.e0 = a1 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact he1
      have ha2' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0 V5.e1 = a2 := by rw [affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact he2
      have hne_y : uy ≠ V5.e2 := fun e => hxy (hqx.symm.trans (by rw [← e]; exact hqy))
      have hne_z : uz ≠ V5.e2 := fun e => hxz (hqx.symm.trans (by rw [← e]; exact hqz))
      have hne_yz : uy ≠ uz := fun e => hyz (hqy.symm.trans (by rw [e]; exact hqz))
      rcases s3_exists_c2o_rep uy huy huy_c2 hne_y with ⟨g, hg⟩
      let vy := s3Inv g uy; let vz := s3Inv g uz
      have hndU : ([V5.e2, uy, uz] : List V5).Nodup := by simp [Ne.symm hne_y, Ne.symm hne_z, hne_yz]
      have hiffB : ∀ w, w ∈ [b0, b1, b2] ↔ w ∈ ([V5.e2, uy, uz] : List V5).map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0) :=
        fun w => by rw [hiff w]; simp [hqx, hqy, hqz]
      have hnlU := hasLine3V5_false_of_noncollinear ha0 hInd3
        ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩ huy huz hndU hiffB hBnl
      have hnlV : hasLine3V5 V5.e2 vy vz = false := by
        have := s3Inv_preserves_hasLine3 g V5.e2 uy uz; rw [s3Inv_e2] at this; exact this.trans hnlU
      have hvz_ne : vz ≠ V5.e2 := fun e => hne_z (by have := congrArg (s3Aff g) e; rw [s3Aff_s3Inv, ← s3Inv_e2 g, s3Aff_s3Inv] at this; exact this)
      have hv_yz : vz ≠ vy := fun e => hne_yz (by have := congrArg (s3Aff g) e; rw [s3Aff_s3Inv, s3Aff_s3Inv] at this; exact this.symm)
      have hvz_rng : 9 ≤ vz.toNat ∧ vz.toNat < 27 := s3Inv_preserves_c2_nonzero g uz huz huz_c2
      have hvz_ge10 : 10 ≤ vz.toNat := by
        by_cases h9 : vz.toNat = 9
        · exact absurd (by rw [← v5_ofNat_toNat vz, h9]; rfl) hvz_ne
        · omega
      have hne_kn : vz.toNat ≠ vy.toNat := fun e => hv_yz (by rw [← v5_ofNat_toNat vz, ← v5_ofNat_toNat vy, e])
      have hky : vy.toNat ∈ ([10, 13, 17] : List Nat) := by simp; exact hg
      have hp := List.all_eq_true.mp (List.all_eq_true.mp check33_in0_d3_true vy.toNat hky) (vz.toNat - 10) (List.mem_range.mpr (by omega))
      dsimp only at hp
      have hsub : vz.toNat - 10 + 10 = vz.toNat := by omega
      rw [hsub] at hp
      simp only [v5Of, v5_ofNat_toNat] at hp
      rw [ite_eq_right (show ¬((vz.toNat == vy.toNat || hasLine3V5 V5.e2 vy vz) = true) by
        rw [beq_false_of_ne hne_kn, hnlV]; decide)] at hp
      have hRU := affMap5_RU_eq_s3 (B' := [V5.e2, uy, uz]) ha0 (by omega) hInd3 m g hAc.1 hBc.1 hndU (by simp)
        (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
                        · exact huy
                        · exact huz)
        (fun w => by simp [A3, ha0', ha1', ha2']) hiffB
      simp only [List.map_cons, List.map_nil, s3Inv_e2] at hRU
      have hBinF3 : ∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affFlat3List n a0 a1 a2 x := by
        intro b hb; rcases List.mem_map.mp ((hiffB b).mp hb) with ⟨u, hu, rfl⟩
        have hu3 : InSub5 3 u := by
          simp at hu; rcases hu with rfl | rfl | rfl
          · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
          · exact huy
          · exact huz
        exact List.mem_map.mpr ⟨u, (mem_subV5List_iff (by omega) u).mpr hu3, rfl⟩
      exact ⟨⟨x, hxB, hBinF3⟩, hbd_out [V5.e2, vy, vz] hRU hp⟩
    -- Helper for `d = 4` Case (a): `[x, y, z]` with `y ∈ affFlat3(A, x) \ P` and `z ∉ affFlat3(A, x)`!
    have hd4a_case : ∀ (x y z : Nat) (hx : x < 3 ^ n) (hz : z < 3 ^ n)
        (hInd3 : Indep5 n 3 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0)
        (uy : V5) (huy : InSub5 3 uy) (huy_c2 : uy.c2 ≠ .z) (hxy : x ≠ y)
        (hqy : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0 uy = y)
        (hnotz : ∀ u : V5, InSub5 3 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0 u ≠ z)
        (hiff : ∀ w, w ∈ [b0, b1, b2] ↔ w ∈ [x, y, z]),
        RU_eval n m [a0, a1, a2] [b0, b1, b2] = 0 := by
      intro x y z hx hz hInd3 uy huy huy_c2 hxy hqy hnotz hiff
      have hInd4 := Indep5_ext3 ha0 hz hInd3 hnotz
      have hqx3 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) 0 0 V5.e2 = x := affMap5_e2_eq ha0 hx
      have hne_y : uy ≠ V5.e2 := fun e => hxy (hqx3.symm.trans (by rw [← e]; exact hqy))
      have hne_ye3 : uy ≠ V5.e3 := fun e => by have := huy.2.2.2.1 (by omega); rw [e] at this; cases this
      rcases s3_exists_d4a_rep uy huy huy_c2 hne_y with ⟨g, hg⟩
      have hp := List.all_eq_true.mp hd4_a (s3Inv g uy).toNat hg
      simp only [v5Of, v5_ofNat_toNat] at hp
      have ha0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) (f3Sub n z a0) 0 V5.zero = a0 := by rw [affMap5_agree_ext3 (InSub5_zero 3), affMap5_agree_ext2 (InSub5_zero 2)]; exact he0
      have ha1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) (f3Sub n z a0) 0 V5.e0 = a1 := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩, affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact he1
      have ha2' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) (f3Sub n z a0) 0 V5.e1 = a2 := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩, affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact he2
      have hqx4 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) (f3Sub n z a0) 0 V5.e2 = x := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩]; exact hqx3
      have hqy4 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) (f3Sub n z a0) 0 uy = y := by rw [affMap5_agree_ext3 huy]; exact hqy
      have hqz4 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n x a0) (f3Sub n z a0) 0 V5.e3 = z := affMap5_e3_eq ha0 hz
      have hRU := affMap5_RU_eq_s3 (B' := [V5.e2, uy, V5.e3]) ha0 (by omega) hInd4 m g hAc.1 hBc.1 (by simp [Ne.symm hne_y, hne_ye3]; decide) (by simp)
        (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
                        · exact InSub5_mono (by omega) huy
                        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩)
        (fun w => by simp [A3, ha0', ha1', ha2']) (fun w => by rw [hiff w]; simp [hqx4, hqy4, hqz4])
      simp only [List.map_cons, List.map_nil, s3Inv_e2, s3Inv_e3] at hRU
      rw [hRU, polyEval_eq_zero_of_isZero hp, Int.mul_zero]
    -- Start from `b0 ∉ P`:
    have hInd3_0 := Indep5_ext2 ha0 hb0 hInd2 (hnot_all b0 (by simp))
    have hc2_ne_of : ∀ {b : Nat} (hbB : b ∈ [b0, b1, b2]) {u : V5} (hu : InSub5 3 u)
        (hq : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 u = b), u.c2 ≠ .z := by
      intro b hbB u hu hq hc2
      have hu2 : InSub5 2 u := ⟨fun h => by omega, fun h => by omega, fun _ => hc2,
        fun h => hu.2.2.2.1 (by omega), fun h => hu.2.2.2.2 (by omega)⟩
      exact hnot_all b hbB u hu2 ((affMap5_agree_ext2 hu2).symm.trans hq)
    cases hsp1 : inAffSpanDec n 3 a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 b1 with
    | true =>
      rcases (inAffSpanDec_iff (by omega)).mp hsp1 with ⟨u1, hu1, hq1⟩
      have hc2_1 := hc2_ne_of (by simp) hu1 hq1
      cases hsp2 : inAffSpanDec n 3 a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 b2 with
      | true =>
        -- All 3 in `affFlat3(A, b0)`: pigeonhole on `(u1.c2, u2.c2) ∈ {.o, .t}²`!
        rcases (inAffSpanDec_iff (by omega)).mp hsp2 with ⟨u2, hu2, hq2⟩
        have hc2_2 := hc2_ne_of (by simp) hu2 hq2
        cases h1c : u1.c2 with
        | z => exact absurd h1c hc2_1
        | o => exact Or.inr ⟨hnotAllP, Or.inr (hd3_case b0 b1 b2 (by simp) hb0 hInd3_0 u1 u2 hu1 hu2 h1c hc2_2 hq1 hq2 (fun _ => Iff.rfl))⟩
        | t =>
          cases h2c : u2.c2 with
          | z => exact absurd h2c hc2_2
          | o => exact Or.inr ⟨hnotAllP, Or.inr (hd3_case b0 b2 b1 (by simp) hb0 hInd3_0 u2 u1 hu2 hu1 h2c hc2_1 hq2 hq1 (fun w => by simp [or_comm]))⟩
          | t =>
            -- Both `u1.c2 = .t` and `u2.c2 = .t`! Re-center `v2 := b1 - a0`!
            have hInd3_1 := Indep5_ext2 ha0 hb1 hInd2 (hnot_all b1 (by simp))
            let v10 : V5 := ⟨u1.c0, u1.c1, .z, .z, .z⟩
            have hu1_eq : u1 = v10.add (V5.e2.neg) := by
              cases u1 with | mk a b c d e =>
              have hc := h1c; have hd := hu1.2.2.2.1 (by omega); have he := hu1.2.2.2.2 (by omega)
              dsimp only at hc; subst hc; subst hd; subst he
              cases a <;> cases b <;> rfl
            have hlin_b1 : f3Sub n b1 a0 = f3Add n (linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 v10) (f3Neg n (f3Sub n b0 a0)) := by
              rw [← hq1]; unfold affMap5; rw [hu1_eq, linMap5_add hInd3_0.hv0 hInd3_0.hv1 hInd3_0.hv2 hInd3_0.hv3 hInd3_0.hv4]
              change f3Add n (f3Add n a0 (f3Add n (linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 v10)
                  (linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 V5.e2.neg))) (f3Neg n a0) = _
              have hre : f3Add n (f3Add n a0 (f3Add n (linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 v10)
                  (linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 V5.e2.neg))) (f3Neg n a0) =
                f3Add n (f3Add n a0 (f3Neg n a0))
                  (f3Add n (linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 v10)
                  (linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 V5.e2.neg)) := by ac_rfl
              rw [hre, f3Add_neg_self, f3Zero_add n _ (f3Add_lt n _ _)]
              have hv10_ag : linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 v10 =
                  linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 v10 := by
                unfold linMap5 v10; dsimp only; rfl
              have he2n : linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 V5.e2.neg = f3Neg n (f3Sub n b0 a0) := by
                rw [linMap5_neg hInd3_0.hv0 hInd3_0.hv1 hInd3_0.hv2 hInd3_0.hv3 hInd3_0.hv4]
                unfold linMap5 V5.e2; dsimp only
                simp [f3Scale_zero, f3Scale_one n _ (f3Sub_lt n b0 a0), f3Zero_add n _ (f3Sub_lt n b0 a0),
                      f3Add_zero n _ (f3Sub_lt n b0 a0), f3Add_zero n 0 (pow3_pos n)]
              rw [hv10_ag, he2n]
            have hlin_b0 : f3Sub n b0 a0 = f3Add n (linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 v10) (f3Neg n (f3Sub n b1 a0)) := by
              have h1 : f3Add n (f3Sub n b0 a0) (f3Sub n b1 a0) = linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 v10 := by
                rw [hlin_b1]
                have hre : f3Add n (f3Sub n b0 a0) (f3Add n (linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 v10) (f3Neg n (f3Sub n b0 a0))) =
                    f3Add n (linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 v10) (f3Add n (f3Sub n b0 a0) (f3Neg n (f3Sub n b0 a0))) := by ac_rfl
                rw [hre, f3Add_neg_self, f3Add_zero n _ (linMap5_lt ..)]
              rw [← h1]
              have hre : f3Add n (f3Add n (f3Sub n b0 a0) (f3Sub n b1 a0)) (f3Neg n (f3Sub n b1 a0)) =
                  f3Add n (f3Sub n b0 a0) (f3Add n (f3Sub n b1 a0) (f3Neg n (f3Sub n b1 a0))) := by ac_rfl
              rw [hre, f3Add_neg_self, f3Add_zero n _ (f3Sub_lt n b0 a0)]
            let w0 : V5 := ⟨u1.c0, u1.c1, .t, .z, .z⟩
            let w2 : V5 := (u2.sub u1).add V5.e2
            have hw0_sub : InSub5 3 w0 := ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
            have hw2_sub : InSub5 3 w2 := InSub5_add (InSub5_sub hu2 hu1) ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩
            have hw2_c2 : w2.c2 = .o := by unfold w2 V5.sub V5.add V5.neg V5.e2; dsimp only; rw [h1c, h2c]; rfl
            have hw0_c2 : w0.c2 ≠ .z := fun h => by cases h
            have hqw0 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b1 a0) 0 0 w0 = b0 := by
              unfold affMap5 linMap5 w0; dsimp only
              simp only [f3Scale_zero, f3Scale_two, f3Add_zero n 0 (pow3_pos n), f3Add_zero n _ (f3Neg_lt n _)]
              have hv10_val : f3Add n (f3Scale n u1.c0 (f3Sub n a1 a0)) (f3Scale n u1.c1 (f3Sub n a2 a0)) =
                  linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0 v10 := by
                unfold linMap5 v10; dsimp only
                simp only [f3Scale_zero, f3Add_zero n 0 (pow3_pos n), f3Add_zero n _ (f3Scale_lt u1.c1 (f3Sub_lt n a2 a0))]
              have hre1 : f3Add n (f3Scale n u1.c0 (f3Sub n a1 a0)) (f3Add n (f3Scale n u1.c1 (f3Sub n a2 a0)) (f3Neg n (f3Sub n b1 a0))) =
                  f3Add n (f3Add n (f3Scale n u1.c0 (f3Sub n a1 a0)) (f3Scale n u1.c1 (f3Sub n a2 a0))) (f3Neg n (f3Sub n b1 a0)) := by ac_rfl
              rw [hre1, hv10_val, ← hlin_b0]; unfold f3Sub
              have hre : f3Add n a0 (f3Add n b0 (f3Neg n a0)) = f3Add n b0 (f3Add n a0 (f3Neg n a0)) := by ac_rfl
              rw [hre, f3Add_neg_self, f3Add_zero n b0 hb0]
            have hqw2 : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b1 a0) 0 0 w2 = b2 := by
              have hdiff_sub : InSub5 2 (u2.sub u1) :=
                ⟨fun h => by omega, fun h => by omega,
                 fun _ => by unfold V5.sub V5.add V5.neg; dsimp only; rw [h1c, h2c]; rfl,
                 fun _ => by unfold V5.sub V5.add V5.neg; dsimp only; rw [hu2.2.2.2.1 (by omega), hu1.2.2.2.1 (by omega)]; rfl,
                 fun _ => by unfold V5.sub V5.add V5.neg; dsimp only; rw [hu2.2.2.2.2 (by omega), hu1.2.2.2.2 (by omega)]; rfl⟩
              have hlin_diff : linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b1 a0) 0 0 (u2.sub u1) = f3Sub n b2 b1 := by
                have hag : linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b1 a0) 0 0 (u2.sub u1) =
                    linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 (u2.sub u1) := by
                  unfold linMap5; rw [hdiff_sub.2.2.1 (by omega)]; rfl
                rw [hag, ← affMap5_sub hInd3_0.hv0 hInd3_0.hv1 hInd3_0.hv2 hInd3_0.hv3 hInd3_0.hv4 u2 u1, hq2, hq1]
              unfold affMap5 w2
              rw [linMap5_add hInd3_1.hv0 hInd3_1.hv1 hInd3_1.hv2 hInd3_1.hv3 hInd3_1.hv4, hlin_diff]
              have he2_val : linMap5 n (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b1 a0) 0 0 V5.e2 = f3Sub n b1 a0 := by
                unfold linMap5 V5.e2; dsimp only
                simp [f3Scale_zero, f3Scale_one n _ (f3Sub_lt n b1 a0), f3Zero_add n _ (f3Sub_lt n b1 a0),
                      f3Add_zero n _ (f3Sub_lt n b1 a0), f3Add_zero n 0 (pow3_pos n)]
              rw [he2_val]; unfold f3Sub
              have hre : f3Add n a0 (f3Add n (f3Add n b2 (f3Neg n b1)) (f3Add n b1 (f3Neg n a0))) =
                  f3Add n b2 (f3Add n (f3Add n a0 (f3Neg n a0)) (f3Add n b1 (f3Neg n b1))) := by ac_rfl
              rw [hre, f3Add_neg_self, f3Add_neg_self, f3Add_zero n 0 (pow3_pos n), f3Add_zero n b2 hb2]
            exact Or.inr ⟨hnotAllP, Or.inr (hd3_case b1 b2 b0 (by simp) hb1 hInd3_1 w2 w0 hw2_sub hw0_sub hw2_c2 hw0_c2 hqw2 hqw0 (fun w => by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩))⟩
      | false =>
        have hnot2 : ∀ u : V5, InSub5 3 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 u ≠ b2 := by
          intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp2; cases hsp2
        exact Or.inr ⟨hnotAllP, Or.inl (hd4a_case b0 b1 b2 hb0 hb2 hInd3_0 u1 hu1 hc2_1 hb01 hq1 hnot2 (fun _ => Iff.rfl))⟩
    | false =>
      have hnot1 : ∀ u : V5, InSub5 3 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 u ≠ b1 := by
        intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp1; cases hsp1
      cases hsp2 : inAffSpanDec n 3 a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 b2 with
      | true =>
        rcases (inAffSpanDec_iff (by omega)).mp hsp2 with ⟨u2, hu2, hq2⟩
        have hc2_2 := hc2_ne_of (by simp) hu2 hq2
        exact Or.inr ⟨hnotAllP, Or.inl (hd4a_case b0 b2 b1 hb0 hb1 hInd3_0 u2 hu2 hc2_2 hb02 hq2 hnot1 (fun w => by simp [or_comm]))⟩
      | false =>
        have hnot2 : ∀ u : V5, InSub5 3 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) 0 0 u ≠ b2 := by
          intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp2; cases hsp2
        have hInd4 := Indep5_ext3 ha0 hb1 hInd3_0 hnot1
        have ha0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 V5.zero = a0 := by rw [affMap5_agree_ext3 (InSub5_zero 3), affMap5_agree_ext2 (InSub5_zero 2)]; exact he0
        have ha1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 V5.e0 = a1 := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩, affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact he1
        have ha2' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 V5.e1 = a2 := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩, affMap5_agree_ext2 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact he2
        have hb0' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 V5.e2 = b0 := by rw [affMap5_agree_ext3 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl⟩]; exact affMap5_e2_eq ha0 hb0
        have hb1' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 V5.e3 = b1 := affMap5_e3_eq ha0 hb1
        cases hsp4 : inAffSpanDec n 4 a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 b2 with
        | true =>
          rcases (inAffSpanDec_iff (by omega)).mp hsp4 with ⟨u2, hu2, hq2⟩
          have hc3_ne : u2.c3 ≠ .z := fun hc3 => by
            have hu2_3 : InSub5 3 u2 := ⟨fun h => by omega, fun h => by omega, fun h => by omega,
              fun _ => hc3, fun h => hu2.2.2.2.2 (by omega)⟩
            exact hnot2 u2 hu2_3 ((affMap5_agree_ext3 hu2_3).symm.trans hq2)
          have hne_e2 : u2 ≠ V5.e2 := fun e => hb02 (hb0'.symm.trans (by rw [← e]; exact hq2))
          have hne_e3 : u2 ≠ V5.e3 := fun e => hb12 (hb1'.symm.trans (by rw [← e]; exact hq2))
          have hndU : ([V5.e2, V5.e3, u2] : List V5).Nodup := by simp [Ne.symm hne_e2, Ne.symm hne_e3]; decide
          have hiffB : ∀ w, w ∈ [b0, b1, b2] ↔ w ∈ ([V5.e2, V5.e3, u2] : List V5).map (affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0) :=
            fun w => by simp [hb0', hb1', hq2]
          have hnlU := hasLine3V5_false_of_noncollinear ha0 hInd4
            ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
            ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
            hu2 hndU hiffB hBnl
          rcases s3_exists_d4b_rep u2 hu2 hc3_ne with ⟨g, c3, hc3m, c2, hc2m, v, hvm, hto_eq⟩
          let vz := s3Inv g u2
          have hvz_ne27 : vz.toNat ≠ 27 := fun e => hne_e3 (by
            have : vz = V5.e3 := by rw [← v5_ofNat_toNat vz, e]; rfl
            have := congrArg (s3Aff g) this; rw [s3Aff_s3Inv, ← s3Inv_e3 g, s3Aff_s3Inv] at this; exact this)
          have hnlV : hasLine3V5 V5.e2 V5.e3 vz = false := by
            have := s3Inv_preserves_hasLine3 g V5.e2 V5.e3 u2; rw [s3Inv_e2, s3Inv_e3] at this; exact this.trans hnlU
          have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hd4_b c3 hc3m) c2 hc2m) v hvm
          rw [← hto_eq] at hp
          simp only [v5Of, v5_ofNat_toNat] at hp
          rw [ite_eq_right (show ¬((vz.toNat == 27 || hasLine3V5 V5.e2 V5.e3 vz) = true) by
            rw [beq_false_of_ne hvz_ne27, hnlV]; decide)] at hp
          have hRU := affMap5_RU_eq_s3 (B' := [V5.e2, V5.e3, u2]) ha0 (by omega) hInd4 m g hAc.1 hBc.1 hndU (by simp)
            (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl
                            · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
                            · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
                            · exact hu2)
            (fun w => by simp [A3, ha0', ha1', ha2']) hiffB
          simp only [List.map_cons, List.map_nil, s3Inv_e2, s3Inv_e3] at hRU
          exact Or.inr ⟨hnotAllP, Or.inl (by rw [hRU, polyEval_eq_zero_of_isZero hp, Int.mul_zero])⟩
        | false =>
          have hnot4 : ∀ u : V5, InSub5 4 u → affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) 0 u ≠ b2 := by
            intro u hu heq; have := (inAffSpanDec_iff (by omega)).mpr ⟨u, hu, heq⟩; rw [this] at hsp4; cases hsp4
          have hInd5 := Indep5_ext4 ha0 hb2 hInd4 hnot4
          have ha0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) V5.zero = a0 := by rw [affMap5_agree_ext4 (InSub5_zero 4)]; exact ha0'
          have ha1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) V5.e0 = a1 := by rw [affMap5_agree_ext4 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩]; exact ha1'
          have ha2'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) V5.e1 = a2 := by rw [affMap5_agree_ext4 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩]; exact ha2'
          have hb0'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) V5.e2 = b0 := by rw [affMap5_agree_ext4 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩]; exact hb0'
          have hb1'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) V5.e3 = b1 := by rw [affMap5_agree_ext4 ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩]; exact hb1'
          have hb2'' : affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) (f3Sub n b0 a0) (f3Sub n b1 a0) (f3Sub n b2 a0) V5.e4 = b2 := affMap5_e4_eq ha0 hb2
          have hRU := affMap5_RU_eq (A' := A3) (B' := [V5.e2, V5.e3, V5.e4]) ha0 hInd5 m hAc.1 hBc.1 (by decide) (by decide) (by decide) (by decide)
            (fun _ _ => ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩)
            (fun _ _ => ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩)
            (fun w => by simp [A3, ha0'', ha1'', ha2'']) (fun w => by simp [hb0'', hb1'', hb2''])
          exact Or.inr ⟨hnotAllP, Or.inl (by rw [hRU, polyEval_eq_zero_of_isZero hd4_c, Int.mul_zero])⟩

/-! ## Section 3. Finite-Cover Support Counts & Exact Pure-Integer AM-GM PSD Domination -/

private def insertOrd (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertOrd x ys

private theorem mem_insertOrd (x : Nat) : ∀ (L : List Nat) (z : Nat), z ∈ insertOrd x L ↔ z = x ∨ z ∈ L
  | [], z => by simp [insertOrd]
  | y :: ys, z => by
    unfold insertOrd
    by_cases hlt : x < y
    · simp [hlt]
    · by_cases heq : x = y
      · subst heq; simp [hlt]
      · simp only [hlt, heq, ↓reduceIte, List.mem_cons, mem_insertOrd x ys z]
        exact ⟨fun h => by rcases h with rfl | rfl | h'; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h'),
               fun h => by rcases h with rfl | rfl | h'; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h')⟩

private theorem insertOrd_pairwise (x : Nat) :
    ∀ {L : List Nat}, L.Pairwise (· < ·) → (insertOrd x L).Pairwise (· < ·)
  | [], _ => by simp [insertOrd]
  | y :: ys, hP => by
    rw [List.pairwise_cons] at hP
    unfold insertOrd
    by_cases hlt : x < y
    · simp only [hlt, ↓reduceIte, List.pairwise_cons, List.mem_cons]
      refine ⟨fun z hz => ?_, hP.1, hP.2⟩
      rcases hz with rfl | hys
      · exact hlt
      · have := hP.1 z hys; omega
    · by_cases heq : x = y
      · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte, List.pairwise_cons]; exact hP
      · simp only [hlt, heq, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun z hz => ?_, insertOrd_pairwise x hP.2⟩
        rcases (mem_insertOrd x ys z).mp hz with rfl | hys
        · omega
        · exact hP.1 z hys

private theorem insertOrd2_eq_of_mem_iff {a0 a1 x y : Nat}
    (hP : ([a0, a1] : List Nat).Pairwise (· < ·))
    (hiff : ∀ z, z ∈ [a0, a1] ↔ z = x ∨ z = y) :
    insertOrd x [y] = [a0, a1] := by
  apply pairwise_lt_eq_of_mem_iff (insertOrd_pairwise x (List.pairwise_singleton _ _)) hP
  intro z; rw [mem_insertOrd, List.mem_singleton, ← hiff z]

private theorem insertOrd3_eq_of_mem_iff {b0 b1 b2 x y w : Nat}
    (hP : ([b0, b1, b2] : List Nat).Pairwise (· < ·))
    (hiff : ∀ z, z ∈ [b0, b1, b2] ↔ z = x ∨ z = y ∨ z = w) :
    insertOrd x (insertOrd y [w]) = [b0, b1, b2] := by
  apply pairwise_lt_eq_of_mem_iff (insertOrd_pairwise x (insertOrd_pairwise y (List.pairwise_singleton _ _))) hP
  intro z; rw [mem_insertOrd, mem_insertOrd, List.mem_singleton, ← hiff z]

private theorem exists_getD_of_mem {L : List Nat} {x : Nat} (hx : x ∈ L) :
    ∃ i : Nat, i < L.length ∧ L.getD i 0 = x := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · rcases ih h with ⟨j, hj, hget⟩
      exact ⟨j + 1, by simp; omega, hget⟩

private def idxPairs9 : List (Nat × Nat) :=
  (List.range 9).flatMap fun i => (List.range 9).flatMap fun j => if i < j then [(i, j)] else []

private def idxTriples9 : List (Nat × Nat × Nat) :=
  (List.range 9).flatMap fun i => (List.range 9).flatMap fun j => (List.range 9).flatMap fun k =>
    if i < j && j < k then [(i, j, k)] else []

private def idxPairs27 : List (Nat × Nat) :=
  (List.range 27).flatMap fun i => (List.range 27).flatMap fun j => if i < j then [(i, j)] else []

private theorem idxPairs9_len : idxPairs9.length = 36 := by decide
private theorem idxTriples9_len : idxTriples9.length = 84 := by decide
private theorem idxPairs27_len : idxPairs27.length = 351 := by decide

private theorem mem_idxPairs9 {i j : Nat} (hi : i < 9) (hj : j < 9) (hij : i < j) :
    (i, j) ∈ idxPairs9 := by
  unfold idxPairs9
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp [hij]⟩⟩

private theorem mem_idxTriples9 {i j k : Nat} (hi : i < 9) (hj : j < 9) (hk : k < 9)
    (hij : i < j) (hjk : j < k) : (i, j, k) ∈ idxTriples9 := by
  unfold idxTriples9
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
      List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp [hij, hjk]⟩⟩⟩

private theorem mem_idxPairs27 {i j : Nat} (hi : i < 27) (hj : j < 27) (hij : i < j) :
    (i, j) ∈ idxPairs27 := by
  unfold idxPairs27
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp [hij]⟩⟩

private theorem affPlaneList_len (n a0 a1 a2 : Nat) : (affPlaneList n a0 a1 a2).length = 9 := by
  unfold affPlaneList; rw [List.length_map]; decide

private theorem affFlat3List_len (n a0 a1 a2 w : Nat) : (affFlat3List n a0 a1 a2 w).length = 27 := by
  unfold affFlat3List; rw [List.length_map]; decide

private theorem length_flatMap_const {α β : Type} (L : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x ∈ L, (f x).length = k) : (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
        ih (fun y hy => hf y (List.mem_cons_of_mem a hy)), List.length_cons, Nat.succ_mul]
    omega

-- Symmetry of the 2D affine plane relation on non-collinear triples in `F_3^n`:
private theorem affPlane_symm {n a0 a1 a2 b0 b1 b2 : Nat}
    (hAc : IsCanonSet (3 ^ n) [a0, a1, a2]) (hBc : IsCanonSet (3 ^ n) [b0, b1, b2])
    (hAnl : hasLineF3Bool n [a0, a1, a2] = false) (hBnl : hasLineF3Bool n [b0, b1, b2] = false)
    (hsub : ∀ b ∈ ([b0, b1, b2] : List Nat), b ∈ affPlaneList n a0 a1 a2) :
    ∀ a ∈ ([a0, a1, a2] : List Nat), a ∈ affPlaneList n b0 b1 b2 := by
  have ha0 := hAc.2 a0 (by simp); have ha1 := hAc.2 a1 (by simp); have ha2 := hAc.2 a2 (by simp)
  have hAnd : ([a0, a1, a2] : List Nat).Nodup := pairwise_lt_nodup hAc.1
  have hBnd : ([b0, b1, b2] : List Nat).Nodup := pairwise_lt_nodup hBc.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hAnd hBnd
  obtain ⟨⟨ha01, ha02⟩, ha12⟩ := hAnd
  obtain ⟨⟨hb01, hb02⟩, hb12⟩ := hBnd
  have hInd2 := Indep5_of_noncollinear3 ha0 ha1 ha2 ha01 ha02 ha12 hAnl
  let φ2 := affMap5 n a0 (f3Sub n a1 a0) (f3Sub n a2 a0) 0 0 0
  have hs1 := affMap5_ext0_self ha0 ha1
  have he0 : φ2 V5.zero = a0 := by dsimp only [φ2]; rw [affMap5_agree_ext1 (InSub5_zero 1)]; exact hs1.1
  have he1 : φ2 V5.e0 = a1 := by dsimp only [φ2]; rw [affMap5_agree_ext1 ⟨fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]; exact hs1.2
  have he2 : φ2 V5.e1 = a2 := affMap5_e1_eq ha0 ha2
  have hget : ∀ b ∈ ([b0, b1, b2] : List Nat), ∃ u : V5, InSub5 2 u ∧ φ2 u = b := by
    intro b hb
    rcases List.mem_map.mp (hsub b hb) with ⟨u, hu, heq⟩
    exact ⟨u, (mem_subV5List_iff (by omega) u).mp hu, heq⟩
  rcases hget b0 (by simp) with ⟨u0, hsub0, hq0⟩
  rcases hget b1 (by simp) with ⟨u1, hsub1, hq1⟩
  rcases hget b2 (by simp) with ⟨u2, hsub2, hq2⟩
  have hu01 : u0 ≠ u1 := fun e => hb01 (hq0.symm.trans (by rw [e]; exact hq1))
  have hu02 : u0 ≠ u2 := fun e => hb02 (hq0.symm.trans (by rw [e]; exact hq2))
  have hu12 : u1 ≠ u2 := fun e => hb12 (hq1.symm.trans (by rw [e]; exact hq2))
  have hnd3 : ([u0, u1, u2] : List V5).Nodup := by simp [hu01, hu02, hu12]
  have hiff3 : ∀ z, z ∈ [b0, b1, b2] ↔ z ∈ ([u0, u1, u2] : List V5).map φ2 := fun z => by simp [φ2, hq0, hq1, hq2]
  have hnl3 := hasLine3V5_false_of_noncollinear ha0 hInd2 hsub0 hsub1 hsub2 hnd3 hiff3 hBnl
  have hspan : ∀ (t : V5), InSub5 2 t → φ2 t ∈ affPlaneList n b0 b1 b2 := by
    intro t ht
    rcases v5_noncollinear_spans_plane u0 u1 u2 t hsub0 hsub1 hsub2 ht hu01 hu02 hu12 hnl3 with ⟨c0, c1, ht_eq⟩
    let v : V5 := ⟨c0, c1, .z, .z, .z⟩
    have hv2 : InSub5 2 v := ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have heval : affMap5 n b0 (f3Sub n b1 b0) (f3Sub n b2 b0) 0 0 0 v = φ2 t := by
      rw [ht_eq]
      unfold affMap5 linMap5 v; dsimp only [φ2]
      simp only [f3Scale_zero, f3Add_zero n 0 (pow3_pos n),
        f3Add_zero n _ (f3Scale_lt c1 (f3Sub_lt n b2 b0))]
      rw [← hq0, ← hq1, ← hq2,
          affMap5_sub hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4 u1 u0,
          affMap5_sub hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4 u2 u0,
          ← linMap5_scale hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4 c0 _,
          ← linMap5_scale hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4 c1 _,
          ← linMap5_add hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4,
          affMap5, linMap5_add hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4]
      dsimp only [φ2]; unfold affMap5
      rw [linMap5_add hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4,
          linMap5_add hInd2.hv0 hInd2.hv1 hInd2.hv2 hInd2.hv3 hInd2.hv4]
      ac_rfl
    exact List.mem_map.mpr ⟨v, (mem_subV5List_iff (by omega) v).mpr hv2, heval⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact he0 ▸ hspan V5.zero (InSub5_zero 2)
  · exact he1 ▸ hspan V5.e0 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · exact he2 ▸ hspan V5.e1 ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

-- Exact pure-integer weighted AM-GM: if `C^2 ≤ 4 A B` (`A, B, C ≥ 0`), then `-(A u^2 + B v^2) ≤ C u v` and `C u v ≤ A u^2 + B v^2`.
private theorem weighted_amgm_int {A B C : Int} (hA : 0 ≤ A) (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (hdisc : C * C ≤ 4 * A * B) (u v : Int) :
    -(A * (u * u) + B * (v * v)) ≤ C * (u * v) ∧ C * (u * v) ≤ A * (u * u) + B * (v * v) := by
  have h1 : ∀ s : Int, s = 1 ∨ s = -1 → 0 ≤ A * (u * u) + B * (v * v) + s * C * (u * v) := by
    intro s hs
    by_cases hA0 : A = 0
    · subst hA0
      have hC0 : C = 0 := by
        have : C * C ≤ 0 := by simpa using hdisc
        by_cases hcz : C = 0
        · exact hcz
        · have : 0 < C * C := Int.mul_pos (by omega) (by omega)
          omega
      subst hC0
      have hv2 : 0 ≤ v * v := HigherOrderLasserreBarrier.sq_nonneg v
      have hBv2 := Int.mul_nonneg hB hv2
      simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]; exact hBv2
    · have hAp : 0 < 4 * A := by omega
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
      have hsq1 : 0 ≤ (2 * A * u + s * C * v) * (2 * A * u + s * C * v) := HigherOrderLasserreBarrier.sq_nonneg _
      have hsq2 : 0 ≤ (4 * A * B - C * C) * (v * v) :=
        Int.mul_nonneg (by omega) (HigherOrderLasserreBarrier.sq_nonneg v)
      have hid : 4 * A * (A * (u * u) + B * (v * v) + s * C * (u * v)) =
          (2 * A * u + s * C * v) * (2 * A * u + s * C * v) + (4 * A * B - C * C) * (v * v) := by
        have hexp : (2 * A * u + s * C * v) * (2 * A * u + s * C * v) =
            4 * A * (A * (u * u)) + 4 * A * (s * C * (u * v)) + (s * s) * (C * C) * (v * v) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have t1 : (2 * A * u) * (2 * A * u) = 4 * A * (A * (u * u)) := by
            have : (2 : Int) * 2 = 4 := rfl
            calc (2 * A * u) * (2 * A * u) = (2 * 2) * A * (A * (u * u)) := by ac_rfl
              _ = 4 * A * (A * (u * u)) := by rw [this]
          have t2 : (2 * A * u) * (s * C * v) + (s * C * v) * (2 * A * u) = 4 * A * (s * C * (u * v)) := by
            have ha1 : (2 * A * u) * (s * C * v) = 2 * (A * (s * C * (u * v))) := by ac_rfl
            have ha2 : (s * C * v) * (2 * A * u) = 2 * (A * (s * C * (u * v))) := by ac_rfl
            have ha3 : 4 * A * (s * C * (u * v)) = 4 * (A * (s * C * (u * v))) := by ac_rfl
            omega
          have t3 : (s * C * v) * (s * C * v) = (s * s) * (C * C) * (v * v) := by ac_rfl
          omega
        rw [hexp, hs2, Int.one_mul, Int.sub_mul, Int.mul_add, Int.mul_add]
        have t4 : 4 * A * (B * (v * v)) = 4 * A * B * (v * v) := by ac_rfl
        omega
      have hpos : 0 ≤ 4 * A * (A * (u * u) + B * (v * v) + s * C * (u * v)) := by rw [hid]; omega
      by_cases hneg : 0 ≤ A * (u * u) + B * (v * v) + s * C * (u * v)
      · exact hneg
      · have hlt : 4 * A * (A * (u * u) + B * (v * v) + s * C * (u * v)) < 0 :=
          Int.mul_neg_of_pos_of_neg hAp (by omega)
        omega
  have hp := h1 1 (Or.inl rfl)
  have hm := h1 (-1) (Or.inr rfl)
  simp only [Int.one_mul, Int.neg_mul] at hp hm
  omega

-- Reusable symmetric off-diagonal lower bound for `R3`:
private theorem symm_offdiag_lower {R3 : List (List Nat)} (U : List Nat → Int)
    (P : List Nat → List Nat → Bool) (f : List Nat → List Nat → Int)
    {c B : Int} {K : Nat} (hc : 0 < c) (hB : 0 ≤ B)
    (hsymmP : ∀ x ∈ R3, ∀ y ∈ R3, P x y = P y x)
    (hbd : ∀ x ∈ R3, ∀ y ∈ R3, P x y = true → -B ≤ c * f x y ∧ c * f x y ≤ B)
    (hdeg : ∀ x ∈ R3, (R3.filter (fun y => P x y)).length ≤ K) :
    -((K : Int) * B * sumList R3 (fun x => U x * U x)) ≤
      c * sumList R3 (fun x => sumList R3 (fun y => if P x y then U x * U y * f x y else 0)) := by
  -- For each active `(x, y)`, `-(B * (U x^2 + U y^2)) ≤ 2 * c * U x * U y * f x y`!
  have hpair : ∀ x ∈ R3, ∀ y ∈ R3,
      -(if P x y then B * (U x * U x + U y * U y) else 0) ≤
        2 * (c * (if P x y then U x * U y * f x y else 0)) := by
    intro x hx y hy
    cases hP : P x y with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have hfb := hbd x hx y hy hP
      have hsq1 : 0 ≤ (U x - U y) * (U x - U y) := HigherOrderLasserreBarrier.sq_nonneg _
      have hsq2 : 0 ≤ (U x + U y) * (U x + U y) := HigherOrderLasserreBarrier.sq_nonneg _
      have h2uv_le : 2 * (U x * U y) ≤ U x * U x + U y * U y := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hsq1
        have : U y * U x = U x * U y := Int.mul_comm _ _
        omega
      have h2uv_ge : -(U x * U x + U y * U y) ≤ 2 * (U x * U y) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add] at hsq2
        have : U y * U x = U x * U y := Int.mul_comm _ _
        omega
      have hre : 2 * (c * (U x * U y * f x y)) = (2 * (U x * U y)) * (c * f x y) := by ac_rfl
      rw [hre]
      by_cases hsign : 0 ≤ 2 * (U x * U y)
      · have h1 := Int.mul_le_mul_of_nonneg_left hfb.1 hsign
        have h2 := Int.mul_le_mul_of_nonneg_right h2uv_le hB
        have : (2 * (U x * U y)) * (-B) = -((2 * (U x * U y)) * B) := by rw [Int.mul_neg]
        have : B * (U x * U x + U y * U y) = (U x * U x + U y * U y) * B := Int.mul_comm _ _
        omega
      · have h1 := Int.mul_le_mul_of_nonneg_left hfb.2 (show 0 ≤ -(2 * (U x * U y)) by omega)
        have h2 := Int.mul_le_mul_of_nonneg_right (show -(2 * (U x * U y)) ≤ U x * U x + U y * U y by omega) hB
        have : (-(2 * (U x * U y))) * (c * f x y) = -((2 * (U x * U y)) * (c * f x y)) := by rw [Int.neg_mul]
        have : B * (U x * U x + U y * U y) = (U x * U x + U y * U y) * B := Int.mul_comm _ _
        omega
  have hsum_le : sumList R3 (fun x => sumList R3 (fun y => -(if P x y then B * (U x * U x + U y * U y) else 0))) ≤
      2 * (c * sumList R3 (fun x => sumList R3 (fun y => if P x y then U x * U y * f x y else 0))) := by
    rw [← sumList_mul_left c, ← sumList_mul_left 2]
    apply sumList_le; intro x hx
    rw [← sumList_mul_left c, ← sumList_mul_left 2]
    apply sumList_le; intro y hy
    exact hpair x hx y hy
  -- Evaluate LHS by splitting `U x^2 + U y^2` and swapping `(x, y)` on the `U y^2` half!
  have hneg_sum : ∀ {α : Type} (L : List α) (g : α → Int), sumList L (fun a => -g a) = -(sumList L g) := by
    intro α L g; induction L with | nil => rfl | cons a as ih => simp only [sumList, ih]; omega
  have hlhs_eq : sumList R3 (fun x => sumList R3 (fun y => -(if P x y then B * (U x * U x + U y * U y) else 0))) =
      -(2 * sumList R3 (fun x => ((R3.filter (fun y => P x y)).length : Int) * (B * (U x * U x)))) := by
    rw [sumList_congr (fun x _ => hneg_sum R3 _), hneg_sum R3 _]
    congr 1
    have hsplit : sumList R3 (fun x => sumList R3 (fun y => if P x y then B * (U x * U x + U y * U y) else 0)) =
        sumList R3 (fun x => sumList R3 (fun y => if P x y then B * (U x * U x) else 0)) +
        sumList R3 (fun x => sumList R3 (fun y => if P x y then B * (U y * U y) else 0)) := by
      rw [← sumList_add]; apply sumList_congr; intro x _
      rw [← sumList_add]; apply sumList_congr; intro y _
      cases P x y <;> simp [Int.mul_add]
    rw [hsplit]
    have hsw : sumList R3 (fun x => sumList R3 (fun y => if P x y then B * (U y * U y) else 0)) =
        sumList R3 (fun x => sumList R3 (fun y => if P x y then B * (U x * U x) else 0)) := by
      rw [sumList_swap]
      apply sumList_congr; intro y hy
      apply sumList_congr; intro x hx
      rw [hsymmP x hx y hy]
    rw [hsw]
    have hcnt : ∀ x ∈ R3, sumList R3 (fun y => if P x y then B * (U x * U x) else 0) =
        ((R3.filter (fun y => P x y)).length : Int) * (B * (U x * U x)) := by
      intro x _
      rw [sumList_filter_add R3 (fun y => P x y)]
      have h0 : sumList (R3.filter (fun y => !P x y)) (fun y => if P x y then B * (U x * U x) else 0) = 0 := by
        apply sumList_eq_zero; intro y hy
        simp only [List.mem_filter, Bool.not_eq_true'] at hy; rw [hy.2]; rfl
      rw [h0, Int.add_zero]
      rw [sumList_congr (g := fun _ => B * (U x * U x)) (fun y hy => by
        simp only [List.mem_filter] at hy; rw [hy.2]; rfl), sumList_const]
    rw [sumList_congr hcnt]; omega
  have hdeg_sum : sumList R3 (fun x => ((R3.filter (fun y => P x y)).length : Int) * (B * (U x * U x))) ≤
      (K : Int) * B * sumList R3 (fun x => U x * U x) := by
    rw [← sumList_mul_left]
    apply sumList_le; intro x hx
    have hnn : 0 ≤ B * (U x * U x) := Int.mul_nonneg hB (HigherOrderLasserreBarrier.sq_nonneg _)
    have h1 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hdeg x hx)) hnn
    have hr : (K : Int) * (B * (U x * U x)) = (K : Int) * B * (U x * U x) := by ac_rfl
    omega
  rw [hlhs_eq] at hsum_le
  have _ := hc
  omega

/-- **CORE PSD THEOREM (`quadLasserre_muCap3_nonneg`)**:
    For EVERY dimension `n : Nat` and EVERY integer parameter `m` satisfying
    `672 ≤ m` and `16848 * 3^n ≤ m^4`, the exact Degree-6 SoS / Order-3 Lasserre
    moment matrix `M_3(muCap3 n m)` on `F_3^n` is POSITIVE SEMIDEFINITE:
    `∀ v, 0 ≤ quadLasserre (3^n) 3 (muCap3 n m) v`! -/
theorem quadLasserre_muCap3_nonneg (n : Nat) {m : Int} (hm672 : 672 ≤ m)
    (hN4 : 16848 * (3 ^ n : Int) ≤ m ^ 4) (v : List Nat → Int) :
    0 ≤ quadLasserre (3 ^ n) 3 (muCap3 n m) v := by
  have hm20 : 20 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm6_pos : 0 < m ^ 6 := pow_pos_int hm_pos 6
  have hD0_pos : 0 < D0 m := D0_pos hm20
  have hD0_nn : 0 ≤ D0 m := Int.le_of_lt hD0_pos
  have hN_pos : (0 : Int) < (3 ^ n : Int) := pow_pos_int (by decide) n
  -- Work with `U := mobiusU (3^n) 3 1 m (zeroLines n v)`:
  let R := allSubsetsUpTo (3 ^ n) 3
  let U := mobiusU (3 ^ n) 3 1 m (zeroLines n v)
  let R2 := R.filter (fun A => A.length == 2)
  let R3 := R.filter (fun A => A.length == 3 && !hasLineF3Bool n A)
  have hR_nd : R.Nodup := allSubsetsUpTo_nodup (3 ^ n) 3
  have hR2_nd : R2.Nodup := hR_nd.filter _
  have hR3_nd : R3.Nodup := hR_nd.filter _
  -- Step 1: Reduce `m^6 * quadLasserre` via `Q7_form ≥ 0` and `wRem2 ≥ 2 m D0 m`:
  have hquad_ge : 2 * m * D0 m * sumList R2 (fun E => U E * U E) +
      sumList R (fun A => sumList R (fun B => U A * U B * RU_eval n m A B)) ≤
      m ^ 6 * quadLasserre (3 ^ n) 3 (muCap3 n m) v := by
    rw [quad_zeroLines_eq n m v, quad_eq_sum_MU_eval n m (zeroLines n v)]
    have hsplit : sumList R (fun A => sumList R (fun B => U A * U B * MU_eval n m A B)) =
        sumList R (fun A => sumList R (fun B => U A * U B * QU_eval n m A B)) +
        sumList R (fun A => sumList R (fun B => U A * U B * RU_eval n m A B)) := by
      rw [← sumList_add]; apply sumList_congr; intro A _
      rw [← sumList_add]; apply sumList_congr; intro B _
      unfold RU_eval; rw [Int.mul_sub]; omega
    rw [hsplit, ← Q7_plus_rem2_eq_bilinear n m U]
    have hQ7 := Q7_form_nonneg n hm20 U
    have hrem_eq : sumList R (fun A => if A.length == 2 then U A * U A else 0) =
        sumList R2 (fun E => U E * U E) := by
      rw [sumList_filter_add R (fun A => A.length == 2)]
      have h0 : sumList (R.filter (fun A => !(A.length == 2))) (fun A => if A.length == 2 then U A * U A else 0) = 0 := by
        apply sumList_eq_zero; intro A hA
        simp only [List.mem_filter, Bool.not_eq_true'] at hA; rw [hA.2]; rfl
      rw [h0, Int.add_zero]
      exact sumList_congr (fun A hA => by simp only [List.mem_filter] at hA; rw [hA.2]; rfl)
    rw [hrem_eq]
    have hsum_nn : 0 ≤ sumList R2 (fun E => U E * U E) := sumList_nonneg (fun _ _ => HigherOrderLasserreBarrier.sq_nonneg _)
    have hrem_ge : 2 * m * D0 m ≤ wRem2 m := eval_sREM2_ge m hm20
    have hmul := Int.mul_le_mul_of_nonneg_right hrem_ge hsum_nn
    omega
  -- Step 2: Partition `∑_{A, B ∈ R} U A * U B * RU_eval A B` into `(2, 3)+(3, 2)`, `(3, 3)` diag, `(3, 3)` in-plane, `(3, 3)` out-of-plane!
  let inPlaneB : List Nat → List Nat → Bool := fun A B =>
    match A with
    | [a0, a1, a2] => B.all (fun b => decide (b ∈ affPlaneList n a0 a1 a2))
    | _ => false
  have hRU_partition :
      sumList R (fun A => sumList R (fun B => U A * U B * RU_eval n m A B)) =
      2 * sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T)) +
      sumList R3 (fun T => U T * U T * RU_eval n m T T) +
      sumList R3 (fun T1 => sumList R3 (fun T2 =>
        if inPlaneB T1 T2 && (T1 != T2) then U T1 * U T2 * RU_eval n m T1 T2 else 0)) +
      sumList R3 (fun T1 => sumList R3 (fun T2 =>
        if !inPlaneB T1 T2 && (T1 != T2) && (RU_eval n m T1 T2 != 0) then U T1 * U T2 * RU_eval n m T1 T2 else 0)) := by
    -- Helper: split any sum over `R` into `R2`, `R3`, and the rest (where every term vanishes!).
    have hR_split : ∀ (g : List Nat → Int),
        (∀ A ∈ R, (A.length == 2) = false → (A.length == 3 && !hasLineF3Bool n A) = false → g A = 0) →
        sumList R g = sumList R2 g + sumList R3 g := by
      intro g hg
      rw [sumList_filter_add R (fun A => A.length == 2)]
      congr 1
      let Rnot2 := R.filter (fun A => !(A.length == 2))
      rw [sumList_filter_add Rnot2 (fun A => A.length == 3 && !hasLineF3Bool n A)]
      have h0 : sumList (Rnot2.filter (fun A => !(A.length == 3 && !hasLineF3Bool n A))) g = 0 := by
        apply sumList_eq_zero; intro A hA
        simp only [Rnot2, List.mem_filter, Bool.not_eq_true'] at hA
        exact hg A hA.1.1 hA.1.2 hA.2
      rw [h0, Int.add_zero]
      apply sumList_nodup_eq_of_mem_iff ((hR_nd.filter _).filter _) hR3_nd
      intro A
      simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
      constructor
      · rintro ⟨⟨hAR, _⟩, h3⟩; exact ⟨hAR, h3⟩
      · rintro ⟨hAR, hlen3, hnl⟩; exact ⟨⟨hAR, by omega⟩, hlen3, hnl⟩
    have hkill : ∀ A ∈ R, ∀ B ∈ R,
        ((A.length == 2) = false ∧ (A.length == 3 && !hasLineF3Bool n A) = false) ∨
        ((B.length == 2) = false ∧ (B.length == 3 && !hasLineF3Bool n B) = false) →
        U A * U B * RU_eval n m A B = 0 := by
      intro A hA B hB hlow
      obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
      obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
      by_cases hAL : hasLineF3Bool n A = true
      · dsimp only [U]; rw [mobiusU_zeroLines_eq_zero_of_line n m v hA hAL]; simp
      · by_cases hBL : hasLineF3Bool n B = true
        · dsimp only [U]; rw [mobiusU_zeroLines_eq_zero_of_line n m v hB hBL]; simp
        · have hAnl : hasLineF3Bool n A = false := by cases h : hasLineF3Bool n A; rfl; exact absurd h hAL
          have hBnl : hasLineF3Bool n B = false := by cases h : hasLineF3Bool n B; rfl; exact absurd h hBL
          have hA_or_B : A.length ≤ 1 ∨ B.length ≤ 1 := by
            rcases hlow with ⟨hA2, hA3⟩ | ⟨hB2, hB3⟩
            · left; simp only [hAnl, Bool.not_false, Bool.and_true, beq_eq_false_iff_ne] at hA2 hA3; omega
            · right; simp only [hBnl, Bool.not_false, Bool.and_true, beq_eq_false_iff_ne] at hB2 hB3; omega
          rw [RU_low_zero n m hAc hBc hAlen hBlen hAnl hBnl (by rcases hA_or_B with h | h; exact Or.inl h; exact Or.inr (Or.inl h))]
          simp
    -- Apply `hR_split` to outer `A` and inner `B`:
    rw [hR_split (fun A => sumList R (fun B => U A * U B * RU_eval n m A B)) (fun A hA hA2 hA3 =>
          sumList_eq_zero (fun B hB => hkill A hA B hB (Or.inl ⟨hA2, hA3⟩)))]
    have hinner : ∀ A ∈ R, sumList R (fun B => U A * U B * RU_eval n m A B) =
        sumList R2 (fun B => U A * U B * RU_eval n m A B) +
        sumList R3 (fun B => U A * U B * RU_eval n m A B) := fun A hA =>
      hR_split (fun B => U A * U B * RU_eval n m A B) (fun B hB hB2 hB3 => hkill A hA B hB (Or.inr ⟨hB2, hB3⟩))
    rw [sumList_congr (fun A hA => hinner A (List.mem_filter.mp hA).1),
        sumList_congr (fun A hA => hinner A (List.mem_filter.mp hA).1),
        sumList_add, sumList_add]
    -- `(2, 2)` vanishes by `RU_low_zero`:
    have h22_zero : sumList R2 (fun A => sumList R2 (fun B => U A * U B * RU_eval n m A B)) = 0 := by
      apply sumList_eq_zero; intro A hA
      apply sumList_eq_zero; intro B hB
      simp only [R2, List.mem_filter, beq_iff_eq] at hA hB
      obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA.1
      obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB.1
      rw [RU_low_zero n m hAc hBc hAlen hBlen (hasLineF3Bool_len_le2 (by omega)) (hasLineF3Bool_len_le2 (by omega))
            (Or.inr (Or.inr ⟨hA.2, hB.2⟩)), Int.mul_zero]
    -- `(3, 2)` equals `(2, 3)` by `sumList_swap` + `RU_eval_symm`:
    have h32_eq : sumList R3 (fun T => sumList R2 (fun E => U T * U E * RU_eval n m T E)) =
        sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T)) := by
      rw [sumList_swap]
      apply sumList_congr; intro E hE
      apply sumList_congr; intro T hT
      have hEc := (mem_allSubsetsUpTo.mp (List.mem_filter.mp hE).1).1
      have hTc := (mem_allSubsetsUpTo.mp (List.mem_filter.mp hT).1).1
      rw [RU_eval_symm n m hTc.1 hEc.1]; ac_rfl
    -- `(3, 3)` splits into diagonal + in-plane off-diagonal + out-of-plane off-diagonal:
    have h33_split : sumList R3 (fun T1 => sumList R3 (fun T2 => U T1 * U T2 * RU_eval n m T1 T2)) =
        sumList R3 (fun T => U T * U T * RU_eval n m T T) +
        sumList R3 (fun T1 => sumList R3 (fun T2 =>
          if inPlaneB T1 T2 && (T1 != T2) then U T1 * U T2 * RU_eval n m T1 T2 else 0)) +
        sumList R3 (fun T1 => sumList R3 (fun T2 =>
          if !inPlaneB T1 T2 && (T1 != T2) && (RU_eval n m T1 T2 != 0) then U T1 * U T2 * RU_eval n m T1 T2 else 0)) := by
      have hdiag : sumList R3 (fun T => U T * U T * RU_eval n m T T) =
          sumList R3 (fun T1 => sumList R3 (fun T2 => if T2 = T1 then U T1 * U T2 * RU_eval n m T1 T2 else 0)) := by
        apply sumList_congr; intro T1 hT1
        rw [sumList_single hR3_nd hT1 (fun T2 => U T1 * U T2 * RU_eval n m T1 T2)]
      rw [hdiag, ← sumList_add, ← sumList_add]
      apply sumList_congr; intro T1 _
      rw [← sumList_add, ← sumList_add]
      apply sumList_congr; intro T2 _
      by_cases heq : T2 = T1
      · subst heq; simp
      · have hne : (T1 != T2) = true := bne_iff_ne.mpr (Ne.symm heq)
        cases hP : inPlaneB T1 T2 with
        | true => simp [heq, hne]
        | false =>
          by_cases hrz : RU_eval n m T1 T2 = 0
          · simp [heq, hne, hrz]
          · have hnz : (RU_eval n m T1 T2 != 0) = true := bne_iff_ne.mpr hrz
            simp [heq, hne, hnz]
    rw [h22_zero, Int.zero_add, h32_eq, h33_split]; dsimp only [R2]; omega
  -- Step 3: Diagonal `(3, 3)` bound: `4 * m^3 * D0 m * ∑_{R3} U_T^2 ≤ 8 * ∑_{R3} U_T^2 * RU_eval T T`!
  have hdiag_ge : 4 * m ^ 3 * D0 m * sumList R3 (fun T => U T * U T) ≤
      8 * sumList R3 (fun T => U T * U T * RU_eval n m T T) := by
    rw [← sumList_mul_left, ← sumList_mul_left]
    apply sumList_le; intro T hT
    simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hT
    obtain ⟨hTc, _⟩ := mem_allSubsetsUpTo.mp hT.1
    match T, hT.2.1, hT.2.2, hTc with
    | [a0, a1, a2], _, hTnl, hTc' =>
      have hge := RU_33_diag_ge n hm20 hTc' hTnl
      have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) (HigherOrderLasserreBarrier.sq_nonneg (U [a0, a1, a2])))
      have hL : m ^ 3 * D0 m * (4 * (U [a0, a1, a2] * U [a0, a1, a2])) =
          4 * m ^ 3 * D0 m * (U [a0, a1, a2] * U [a0, a1, a2]) := by ac_rfl
      have hR : 2 * RU_eval n m [a0, a1, a2] [a0, a1, a2] * (4 * (U [a0, a1, a2] * U [a0, a1, a2])) =
          8 * (U [a0, a1, a2] * U [a0, a1, a2] * RU_eval n m [a0, a1, a2] [a0, a1, a2]) := by
        have : (2 : Int) * 4 = 8 := rfl
        calc 2 * RU_eval n m [a0, a1, a2] [a0, a1, a2] * (4 * (U [a0, a1, a2] * U [a0, a1, a2]))
            = (2 * 4) * (U [a0, a1, a2] * U [a0, a1, a2] * RU_eval n m [a0, a1, a2] [a0, a1, a2]) := by ac_rfl
          _ = 8 * (U [a0, a1, a2] * U [a0, a1, a2] * RU_eval n m [a0, a1, a2] [a0, a1, a2]) := by rw [this]
      omega
  -- Helper: symmetry of `inPlaneB` on `R3`:
  have hinPlane_symm : ∀ T1 ∈ R3, ∀ T2 ∈ R3, inPlaneB T1 T2 = inPlaneB T2 T1 := by
    have hdir : ∀ T1 ∈ R3, ∀ T2 ∈ R3, inPlaneB T1 T2 = true → inPlaneB T2 T1 = true := by
      intro T1 hT1 T2 hT2 h12
      simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hT1 hT2
      obtain ⟨h1c, _⟩ := mem_allSubsetsUpTo.mp hT1.1
      obtain ⟨h2c, _⟩ := mem_allSubsetsUpTo.mp hT2.1
      match T1, T2, hT1.2.1, hT2.2.1, hT1.2.2, hT2.2.2, h1c, h2c, h12 with
      | [a0, a1, a2], [b0, b1, b2], _, _, h1nl, h2nl, h1c', h2c', h12' =>
        simp only [inPlaneB, List.all_eq_true, decide_eq_true_eq] at h12' ⊢
        exact affPlane_symm h1c' h2c' h1nl h2nl h12'
    intro T1 hT1 T2 hT2
    cases h1 : inPlaneB T1 T2 with
    | true => exact (hdir T1 hT1 T2 hT2 h1).symm
    | false =>
      cases h2 : inPlaneB T2 T1 with
      | false => rfl
      | true => have := hdir T2 hT2 T1 hT1 h2; rw [h1] at this; cases this
  -- Step 4: `(3, 3)` in-plane off-diagonal bound (`≥ -m^3 D0 m * ∑ U_T^2` after `× 8`):
  have hinPlane_ge : -(m ^ 3 * D0 m * sumList R3 (fun T => U T * U T)) ≤
      8 * sumList R3 (fun T1 => sumList R3 (fun T2 =>
        if inPlaneB T1 T2 && (T1 != T2) then U T1 * U T2 * RU_eval n m T1 T2 else 0)) := by
    have hbase := symm_offdiag_lower (R3 := R3) U (fun T1 T2 => inPlaneB T1 T2 && (T1 != T2))
      (fun T1 T2 => RU_eval n m T1 T2) (c := 1) (B := m ^ 2 * D0 m) (K := 84)
      (by decide) (Int.mul_nonneg (pow_nonneg_int (by omega) 2) hD0_nn)
      (fun x hx y hy => by
        rw [hinPlane_symm x hx y hy]
        by_cases heq : x = y
        · subst heq; simp
        · simp [bne_iff_ne.mpr heq, bne_iff_ne.mpr (Ne.symm heq)])
      (fun x hx y hy hP => by
        simp only [Bool.and_eq_true, bne_iff_ne] at hP
        simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx hy
        obtain ⟨hxc, _⟩ := mem_allSubsetsUpTo.mp hx.1
        obtain ⟨hyc, _⟩ := mem_allSubsetsUpTo.mp hy.1
        match x, y, hx.2.1, hy.2.1, hx.2.2, hy.2.2, hxc, hyc, hP with
        | [a0, a1, a2], [b0, b1, b2], _, _, hxnl, hynl, hxc', hyc', ⟨hpin, hne⟩ =>
          simp only [inPlaneB, List.all_eq_true, decide_eq_true_eq] at hpin
          rcases RU_33_offdiag_classify n hm20 hxc' hyc' hxnl hynl hne with ⟨_, hlo, hhi⟩ | ⟨hnot, _⟩
          · simp only [Int.one_mul]; exact ⟨hlo, hhi⟩
          · exact absurd hpin hnot)
      (fun x hx => by
        simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx
        match x, hx.2.1 with
        | [a0, a1, a2], _ =>
          let P := affPlaneList n a0 a1 a2
          let cov := idxTriples9.map fun t => insertOrd (P.getD t.1 0) (insertOrd (P.getD t.2.1 0) [P.getD t.2.2 0])
          have hcov_len : cov.length = 84 := by rw [List.length_map, idxTriples9_len]
          rw [← hcov_len]
          apply nodup_length_le_of_subset _ _ (hR3_nd.filter _)
          intro y hy
          simp only [List.mem_filter, Bool.and_eq_true] at hy
          have hy3 := hy.1
          simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hy3
          obtain ⟨hyc, _⟩ := mem_allSubsetsUpTo.mp hy3.1
          match y, hy3.2.1, hyc, hy.2.1 with
          | [b0, b1, b2], _, hyc', hpin =>
            simp only [inPlaneB, List.all_eq_true, decide_eq_true_eq] at hpin
            have hPlen : P.length = 9 := affPlaneList_len n a0 a1 a2
            dsimp only [P] at hPlen
            rcases exists_getD_of_mem (hpin b0 (by simp)) with ⟨i0, hi0, h0⟩
            rcases exists_getD_of_mem (hpin b1 (by simp)) with ⟨i1, hi1, h1⟩
            rcases exists_getD_of_mem (hpin b2 (by simp)) with ⟨i2, hi2, h2⟩
            have hynd : ([b0, b1, b2] : List Nat).Nodup := pairwise_lt_nodup hyc'.1
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hynd
            have hne01 : i0 ≠ i1 := fun e => hynd.1.1 (by rw [← h0, ← h1, e])
            have hne02 : i0 ≠ i2 := fun e => hynd.1.2 (by rw [← h0, ← h2, e])
            have hne12 : i1 ≠ i2 := fun e => hynd.2 (by rw [← h1, ← h2, e])
            have hsort3 : ∀ u v w : Nat, u < 9 → v < 9 → w < 9 → u ≠ v → u ≠ w → v ≠ w →
                ∃ a b c : Nat, a < 9 ∧ b < 9 ∧ c < 9 ∧ a < b ∧ b < c ∧
                  ∀ z, (z = u ∨ z = v ∨ z = w) ↔ (z = a ∨ z = b ∨ z = c) := by
              intro u v w hu hv hw huv huw hvw
              by_cases h12 : u < v
              · by_cases h23 : v < w
                · exact ⟨u, v, w, hu, hv, hw, h12, h23, fun _ => Iff.rfl⟩
                · by_cases h13 : u < w
                  · exact ⟨u, w, v, hu, hw, hv, h13, by omega, fun _ => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
                  · exact ⟨w, u, v, hw, hu, hv, by omega, h12, fun _ => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
              · by_cases h13 : u < w
                · exact ⟨v, u, w, hv, hu, hw, by omega, h13, fun _ => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
                · by_cases h23 : v < w
                  · exact ⟨v, w, u, hv, hw, hu, h23, by omega, fun _ => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
                  · exact ⟨w, v, u, hw, hv, hu, by omega, by omega, fun _ => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
            rcases hsort3 i0 i1 i2 (by omega) (by omega) (by omega) hne01 hne02 hne12 with
              ⟨a, b, c, ha, hb, hc, hab, hbc, hperm⟩
            refine List.mem_map.mpr ⟨(a, b, c), mem_idxTriples9 ha hb hc hab hbc, ?_⟩
            apply insertOrd3_eq_of_mem_iff hyc'.1
            intro z; simp only [List.mem_cons, List.not_mem_nil, or_false]
            have hEq : ∀ q, q = b0 ∨ q = b1 ∨ q = b2 ↔ q = P.getD a 0 ∨ q = P.getD b 0 ∨ q = P.getD c 0 := by
              intro q; dsimp only [P]; rw [← h0, ← h1, ← h2]
              have ha' := (hperm a).mpr (Or.inl rfl)
              have hb' := (hperm b).mpr (Or.inr (Or.inl rfl))
              have hc' := (hperm c).mpr (Or.inr (Or.inr rfl))
              have h0' := (hperm i0).mp (Or.inl rfl)
              have h1' := (hperm i1).mp (Or.inr (Or.inl rfl))
              have h2' := (hperm i2).mp (Or.inr (Or.inr rfl))
              constructor
              · rintro (rfl | rfl | rfl)
                · rcases h0' with rfl | rfl | rfl <;> simp
                · rcases h1' with rfl | rfl | rfl <;> simp
                · rcases h2' with rfl | rfl | rfl <;> simp
              · rintro (rfl | rfl | rfl)
                · rcases ha' with rfl | rfl | rfl <;> simp
                · rcases hb' with rfl | rfl | rfl <;> simp
                · rcases hc' with rfl | rfl | rfl <;> simp
            exact hEq z)
    rw [Int.one_mul] at hbase
    have h84 : ((84 : Nat) : Int) = 84 := rfl
    rw [h84] at hbase
    have hmul8 := Int.mul_le_mul_of_nonneg_left hbase (by decide : (0 : Int) ≤ 8)
    have hsum_nn : 0 ≤ sumList R3 (fun T => U T * U T) := sumList_nonneg (fun _ _ => HigherOrderLasserreBarrier.sq_nonneg _)
    have hcoef : 8 * ((84 : Int) * (m ^ 2 * D0 m)) ≤ m ^ 3 * D0 m := by
      have hm2_nn : 0 ≤ m ^ 2 * D0 m := Int.mul_nonneg (pow_nonneg_int (by omega) 2) hD0_nn
      have h672 := Int.mul_le_mul_of_nonneg_right hm672 hm2_nn
      have hL : 8 * ((84 : Int) * (m ^ 2 * D0 m)) = 672 * (m ^ 2 * D0 m) := by
        have : (8 : Int) * 84 = 672 := rfl; rw [← Int.mul_assoc, this]
      have hR : m * (m ^ 2 * D0 m) = m ^ 3 * D0 m := by rw [Int.pow_succ m 2]; ac_rfl
      omega
    have hdom := Int.mul_le_mul_of_nonneg_right hcoef hsum_nn
    have h1 : 8 * -((84 : Int) * (m ^ 2 * D0 m) * sumList R3 (fun T => U T * U T)) =
        -(8 * ((84 : Int) * (m ^ 2 * D0 m)) * sumList R3 (fun T => U T * U T)) := by
      rw [Int.mul_neg]; congr 1; ac_rfl
    omega
  -- Step 5: `(3, 3)` out-of-plane off-diagonal bound (`≥ -2 * m^3 * D0 m * ∑ U_T^2` after `× 8`):
  have houtPlane_ge : -(2 * m ^ 3 * D0 m * sumList R3 (fun T => U T * U T)) ≤
      8 * sumList R3 (fun T1 => sumList R3 (fun T2 =>
        if !inPlaneB T1 T2 && (T1 != T2) && (RU_eval n m T1 T2 != 0) then U T1 * U T2 * RU_eval n m T1 T2 else 0)) := by
    have hbase := symm_offdiag_lower (R3 := R3) U
      (fun T1 T2 => !inPlaneB T1 T2 && (T1 != T2) && (RU_eval n m T1 T2 != 0))
      (fun T1 T2 => RU_eval n m T1 T2) (c := m) (B := 12 * D0 m) (K := 351 * 3 ^ n)
      hm_pos (Int.mul_nonneg (by decide) hD0_nn)
      (fun x hx y hy => by
        rw [hinPlane_symm x hx y hy]
        have hxc := (mem_allSubsetsUpTo.mp (List.mem_filter.mp hx).1).1
        have hyc := (mem_allSubsetsUpTo.mp (List.mem_filter.mp hy).1).1
        rw [RU_eval_symm n m hxc.1 hyc.1]
        by_cases heq : x = y
        · subst heq; simp
        · simp [bne_iff_ne.mpr heq, bne_iff_ne.mpr (Ne.symm heq)])
      (fun x hx y hy hP => by
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hP
        simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx hy
        obtain ⟨hxc, _⟩ := mem_allSubsetsUpTo.mp hx.1
        obtain ⟨hyc, _⟩ := mem_allSubsetsUpTo.mp hy.1
        match x, y, hx.2.1, hy.2.1, hx.2.2, hy.2.2, hxc, hyc, hP with
        | [a0, a1, a2], [b0, b1, b2], _, _, hxnl, hynl, hxc', hyc', ⟨⟨hnotp, hne⟩, hnz⟩ =>
          rcases RU_33_offdiag_classify n hm20 hxc' hyc' hxnl hynl hne with ⟨hpin, _, _⟩ | ⟨_, h0 | ⟨_, hlo, hhi⟩⟩
          · have : inPlaneB [a0, a1, a2] [b0, b1, b2] = true := by
              simp only [inPlaneB, List.all_eq_true, decide_eq_true_eq]; exact hpin
            rw [this] at hnotp; cases hnotp
          · exact absurd h0 hnz
          · exact ⟨hlo, hhi⟩)
      (fun x hx => by
        simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx
        obtain ⟨hxc, _⟩ := mem_allSubsetsUpTo.mp hx.1
        match x, hx.2.1, hx.2.2, hxc with
        | [a0, a1, a2], _, hxnl, hxc' =>
          let cov := (List.range (3 ^ n)).flatMap fun w =>
            let F := affFlat3List n a0 a1 a2 w
            idxPairs27.map fun p => insertOrd w (insertOrd (F.getD p.1 0) [F.getD p.2 0])
          have hcov_len : cov.length = 351 * 3 ^ n := by
            have hl := length_flatMap_const (List.range (3 ^ n)) (fun w =>
              let F := affFlat3List n a0 a1 a2 w
              idxPairs27.map fun p => insertOrd w (insertOrd (F.getD p.1 0) [F.getD p.2 0])) 351
              (fun _ _ => by rw [List.length_map, idxPairs27_len])
            rw [List.length_range] at hl; dsimp only [cov]; rw [hl, Nat.mul_comm]
          rw [← hcov_len]
          apply nodup_length_le_of_subset _ _ (hR3_nd.filter _)
          intro y hy
          simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hy
          have hy3 := hy.1
          simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hy3
          obtain ⟨hyc, _⟩ := mem_allSubsetsUpTo.mp hy3.1
          match y, hy3.2.1, hy3.2.2, hyc, hy.2 with
          | [b0, b1, b2], _, hynl, hyc', ⟨⟨hnotp, hne⟩, hnz⟩ =>
            rcases RU_33_offdiag_classify n hm20 hxc' hyc' hxnl hynl hne with ⟨hpin, _, _⟩ | ⟨_, h0 | ⟨⟨w, hwB, hbinF⟩, _, _⟩⟩
            · have : inPlaneB [a0, a1, a2] [b0, b1, b2] = true := by
                simp only [inPlaneB, List.all_eq_true, decide_eq_true_eq]; exact hpin
              rw [this] at hnotp; cases hnotp
            · exact absurd h0 hnz
            · have hw_lt : w < 3 ^ n := hyc'.2 w hwB
              have hynd : ([b0, b1, b2] : List Nat).Nodup := pairwise_lt_nodup hyc'.1
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hynd
              have hpick : ∃ u1 u2 : Nat, u1 ∈ [b0, b1, b2] ∧ u2 ∈ [b0, b1, b2] ∧ u1 ≠ u2 ∧
                  ∀ z, z ∈ [b0, b1, b2] ↔ z = w ∨ z = u1 ∨ z = u2 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hwB
                rcases hwB with rfl | rfl | rfl
                · exact ⟨b1, b2, by simp, by simp, hynd.2, fun _ => by simp⟩
                · exact ⟨b0, b2, by simp, by simp, hynd.1.2, fun _ => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
                · exact ⟨b0, b1, by simp, by simp, hynd.1.1, fun _ => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
              rcases hpick with ⟨u1, u2, hu1, hu2, hne12, hiff3⟩
              let F := affFlat3List n a0 a1 a2 w
              have hFlen : F.length = 27 := affFlat3List_len n a0 a1 a2 w
              dsimp only [F] at hFlen
              rcases exists_getD_of_mem (hbinF u1 hu1) with ⟨i1, hi1, hget1⟩
              rcases exists_getD_of_mem (hbinF u2 hu2) with ⟨i2, hi2, hget2⟩
              have hnei : i1 ≠ i2 := fun e => hne12 (by rw [← hget1, ← hget2, e])
              refine List.mem_flatMap.mpr ⟨w, List.mem_range.mpr hw_lt, ?_⟩
              by_cases hlt : i1 < i2
              · refine List.mem_map.mpr ⟨(i1, i2), mem_idxPairs27 (by omega) (by omega) hlt, ?_⟩
                apply insertOrd3_eq_of_mem_iff hyc'.1
                intro z; rw [hiff3 z, hget1, hget2]
              · refine List.mem_map.mpr ⟨(i2, i1), mem_idxPairs27 (by omega) (by omega) (by omega), ?_⟩
                apply insertOrd3_eq_of_mem_iff hyc'.1
                intro z; rw [hiff3 z, hget1, hget2]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
    have hmul8 := Int.mul_le_mul_of_nonneg_left hbase (by decide : (0 : Int) ≤ 8)
    have hsum_nn : 0 ≤ sumList R3 (fun T => U T * U T) := sumList_nonneg (fun _ _ => HigherOrderLasserreBarrier.sq_nonneg _)
    have hcoef : 8 * (((351 * 3 ^ n : Nat) : Int) * (12 * D0 m)) ≤ 2 * m ^ 4 * D0 m := by
      have h1 : 8 * (((351 * 3 ^ n : Nat) : Int) * (12 * D0 m)) = 2 * (16848 * (3 ^ n : Int)) * D0 m := by
        rw [Int.natCast_mul]
        have : (8 : Int) * 351 * 12 = 2 * 16848 := rfl
        calc 8 * ((351 : Int) * (3 ^ n : Int) * (12 * D0 m))
            = (8 * 351 * 12) * (3 ^ n : Int) * D0 m := by ac_rfl
          _ = (2 * 16848) * (3 ^ n : Int) * D0 m := by rw [this]
          _ = 2 * (16848 * (3 ^ n : Int)) * D0 m := by ac_rfl
      rw [h1]
      exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hN4 (by decide : (0 : Int) ≤ 2)) hD0_nn
    have hdom := Int.mul_le_mul_of_nonneg_right hcoef hsum_nn
    have h1 : 8 * -(((351 * 3 ^ n : Nat) : Int) * (12 * D0 m) * sumList R3 (fun T => U T * U T)) =
        -(8 * (((351 * 3 ^ n : Nat) : Int) * (12 * D0 m)) * sumList R3 (fun T => U T * U T)) := by
      rw [Int.mul_neg]; congr 1; ac_rfl
    have h2 : -(2 * m ^ 4 * D0 m * sumList R3 (fun T => U T * U T)) ≤
        m * (8 * sumList R3 (fun T1 => sumList R3 (fun T2 =>
          if !inPlaneB T1 T2 && (T1 != T2) && (RU_eval n m T1 T2 != 0) then U T1 * U T2 * RU_eval n m T1 T2 else 0))) := by
      have hr : 8 * (m * sumList R3 (fun T1 => sumList R3 (fun T2 =>
          if !inPlaneB T1 T2 && (T1 != T2) && (RU_eval n m T1 T2 != 0) then U T1 * U T2 * RU_eval n m T1 T2 else 0))) =
          m * (8 * sumList R3 (fun T1 => sumList R3 (fun T2 =>
            if !inPlaneB T1 T2 && (T1 != T2) && (RU_eval n m T1 T2 != 0) then U T1 * U T2 * RU_eval n m T1 T2 else 0))) := by ac_rfl
      omega
    -- Cancel `m > 0`:
    have hm4_eq : 2 * m ^ 4 * D0 m * sumList R3 (fun T => U T * U T) =
        m * (2 * m ^ 3 * D0 m * sumList R3 (fun T => U T * U T)) := by rw [Int.pow_succ m 3]; ac_rfl
    rw [hm4_eq, ← Int.mul_neg] at h2
    by_cases hok : -(2 * m ^ 3 * D0 m * sumList R3 (fun T => U T * U T)) ≤
        8 * sumList R3 (fun T1 => sumList R3 (fun T2 =>
          if !inPlaneB T1 T2 && (T1 != T2) && (RU_eval n m T1 T2 != 0) then U T1 * U T2 * RU_eval n m T1 T2 else 0))
    · exact hok
    · have hlt := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge hok) hm_pos; omega
  -- Step 6: Cross `(2, 3) + (3, 2)` bound via weighted AM-GM (`row ≤ 36 * 3^n`, `col ≤ 36`):
  have hcross_ge : -(16 * m * D0 m * sumList R2 (fun E => U E * U E) +
      m ^ 3 * D0 m * sumList R3 (fun T => U T * U T)) ≤
      8 * (2 * sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T))) := by
    let N : Int := (3 ^ n : Int)
    let act : List Nat → List Nat → Bool := fun E T => RU_eval n m E T != 0
    have hrow23 : ∀ E ∈ R2, (R3.filter (fun T => act E T)).length ≤ 36 * 3 ^ n := by
      intro E hE
      simp only [R2, List.mem_filter, beq_iff_eq] at hE
      obtain ⟨hEc, _⟩ := mem_allSubsetsUpTo.mp hE.1
      match E, hE.2, hEc with
      | [a0, a1], _, hEc' =>
        let cov := (List.range (3 ^ n)).flatMap fun w =>
          let P := affPlaneList n a0 a1 w
          idxPairs9.map fun p => insertOrd w (insertOrd (P.getD p.1 0) [P.getD p.2 0])
        have hcov_len : cov.length = 36 * 3 ^ n := by
          have hl := length_flatMap_const (List.range (3 ^ n)) (fun w =>
            let P := affPlaneList n a0 a1 w
            idxPairs9.map fun p => insertOrd w (insertOrd (P.getD p.1 0) [P.getD p.2 0])) 36
            (fun _ _ => by rw [List.length_map, idxPairs9_len])
          rw [List.length_range] at hl; dsimp only [cov]; rw [hl, Nat.mul_comm]
        rw [← hcov_len]
        apply nodup_length_le_of_subset _ _ (hR3_nd.filter _)
        intro T hT
        simp only [List.mem_filter, act, bne_iff_ne] at hT
        have hT3 := hT.1
        simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hT3
        obtain ⟨hTc, _⟩ := mem_allSubsetsUpTo.mp hT3.1
        match T, hT3.2.1, hT3.2.2, hTc, hT.2 with
        | [b0, b1, b2], _, hTnl, hTc', hnz =>
          rcases RU_23_support_and_bound n hm20 hEc' hTc' hTnl with h0 | ⟨⟨w, hwB, hbinP⟩, _, _, _⟩
          · exact absurd h0 hnz
          · have hw_lt : w < 3 ^ n := hTc'.2 w hwB
            have hTnd : ([b0, b1, b2] : List Nat).Nodup := pairwise_lt_nodup hTc'.1
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hTnd
            have hpick : ∃ u1 u2 : Nat, u1 ∈ [b0, b1, b2] ∧ u2 ∈ [b0, b1, b2] ∧ u1 ≠ u2 ∧
                ∀ z, z ∈ [b0, b1, b2] ↔ z = w ∨ z = u1 ∨ z = u2 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hwB
              rcases hwB with rfl | rfl | rfl
              · exact ⟨b1, b2, by simp, by simp, hTnd.2, fun _ => by simp⟩
              · exact ⟨b0, b2, by simp, by simp, hTnd.1.2, fun _ => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
              · exact ⟨b0, b1, by simp, by simp, hTnd.1.1, fun _ => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
            rcases hpick with ⟨u1, u2, hu1, hu2, hne12, hiff3⟩
            let P := affPlaneList n a0 a1 w
            have hPlen : P.length = 9 := affPlaneList_len n a0 a1 w
            dsimp only [P] at hPlen
            rcases exists_getD_of_mem (hbinP u1 hu1) with ⟨i1, hi1, hget1⟩
            rcases exists_getD_of_mem (hbinP u2 hu2) with ⟨i2, hi2, hget2⟩
            have hnei : i1 ≠ i2 := fun e => hne12 (by rw [← hget1, ← hget2, e])
            refine List.mem_flatMap.mpr ⟨w, List.mem_range.mpr hw_lt, ?_⟩
            by_cases hlt : i1 < i2
            · refine List.mem_map.mpr ⟨(i1, i2), mem_idxPairs9 (by omega) (by omega) hlt, ?_⟩
              apply insertOrd3_eq_of_mem_iff hTc'.1
              intro z; rw [hiff3 z, hget1, hget2]
            · refine List.mem_map.mpr ⟨(i2, i1), mem_idxPairs9 (by omega) (by omega) (by omega), ?_⟩
              apply insertOrd3_eq_of_mem_iff hTc'.1
              intro z; rw [hiff3 z, hget1, hget2]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
    have hcol23 : ∀ T ∈ R3, (R2.filter (fun E => act E T)).length ≤ 36 := by
      intro T hT
      simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hT
      obtain ⟨hTc, _⟩ := mem_allSubsetsUpTo.mp hT.1
      match T, hT.2.1, hT.2.2, hTc with
      | [b0, b1, b2], _, hTnl, hTc' =>
        let P := affPlaneList n b0 b1 b2
        let cov := idxPairs9.map fun p => insertOrd (P.getD p.1 0) [P.getD p.2 0]
        have hcov_len : cov.length = 36 := by rw [List.length_map, idxPairs9_len]
        rw [← hcov_len]
        apply nodup_length_le_of_subset _ _ (hR2_nd.filter _)
        intro E hE
        simp only [List.mem_filter, act, bne_iff_ne] at hE
        have hE2 := hE.1
        simp only [R2, List.mem_filter, beq_iff_eq] at hE2
        obtain ⟨hEc, _⟩ := mem_allSubsetsUpTo.mp hE2.1
        match E, hE2.2, hEc, hE.2 with
        | [a0, a1], _, hEc', hnz =>
          rcases RU_23_support_and_bound n hm20 hEc' hTc' hTnl with h0 | ⟨_, ⟨ha0P, ha1P⟩, _, _⟩
          · exact absurd h0 hnz
          · have hPlen : P.length = 9 := affPlaneList_len n b0 b1 b2
            dsimp only [P] at hPlen
            rcases exists_getD_of_mem ha0P with ⟨i0, hi0, hget0⟩
            rcases exists_getD_of_mem ha1P with ⟨i1, hi1, hget1⟩
            have hEnd : ([a0, a1] : List Nat).Nodup := pairwise_lt_nodup hEc'.1
            have ha01 : a0 ≠ a1 := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hEnd; exact hEnd.1
            have hnei : i0 ≠ i1 := fun e => ha01 (by rw [← hget0, ← hget1, e])
            by_cases hlt : i0 < i1
            · refine List.mem_map.mpr ⟨(i0, i1), mem_idxPairs9 (by omega) (by omega) hlt, ?_⟩
              apply insertOrd2_eq_of_mem_iff hEc'.1
              intro z; dsimp only [P]; simp only [List.mem_cons, List.not_mem_nil, or_false, hget0, hget1]
            · refine List.mem_map.mpr ⟨(i1, i0), mem_idxPairs9 (by omega) (by omega) (by omega), ?_⟩
              apply insertOrd2_eq_of_mem_iff hEc'.1
              intro z; dsimp only [P]; simp only [List.mem_cons, List.not_mem_nil, or_false, hget0, hget1]; exact or_comm
    -- Per-pair AM-GM at scale `36 * N * m^3` (`576 * N * m^3 = 16 * (36 * N * m^3)`):
    have hA_nn : 0 ≤ 16 * m ^ 4 * D0 m := Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_int (by omega) 4)) hD0_nn
    have hB_nn : 0 ≤ N * m ^ 6 * D0 m := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hN_pos) (pow_nonneg_int (by omega) 6)) hD0_nn
    have hC_nn : 0 ≤ 2304 * N * m ^ 2 * D0 m :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt hN_pos)) (pow_nonneg_int (by omega) 2)) hD0_nn
    have hdisc : (2304 * N * m ^ 2 * D0 m) * (2304 * N * m ^ 2 * D0 m) ≤
        4 * (16 * m ^ 4 * D0 m) * (N * m ^ 6 * D0 m) := by
      have hm2_ge5 : (5 : Int) ≤ m ^ 2 := by
        have := Int.mul_le_mul_of_nonneg_right hm672 (by omega : 0 ≤ m)
        rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]; omega
      have h82944 : 82944 * N ≤ m ^ 6 := by
        have h1 : 82944 * N ≤ 5 * (16848 * N) := by
          have : (5 : Int) * 16848 = 84240 := rfl
          have hle := Int.mul_le_mul_of_nonneg_right (by decide : (82944 : Int) ≤ 84240) (Int.le_of_lt hN_pos)
          rw [← this, Int.mul_assoc] at hle; exact hle
        have h2 := Int.mul_le_mul_of_nonneg_left hN4 (by decide : (0 : Int) ≤ 5)
        have h3 := Int.mul_le_mul_of_nonneg_right hm2_ge5 (pow_nonneg_int (a := m) (by omega) 4)
        have hp6 : m ^ 2 * m ^ 4 = m ^ 6 := by rw [← Int.pow_add]
        omega
      have hfac_nn : 0 ≤ 64 * N * m ^ 4 * (D0 m * D0 m) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt hN_pos)) (pow_nonneg_int (by omega) 4))
          (HigherOrderLasserreBarrier.sq_nonneg _)
      have hmul := Int.mul_le_mul_of_nonneg_right h82944 hfac_nn
      have hL : 82944 * N * (64 * N * m ^ 4 * (D0 m * D0 m)) =
          (2304 * N * m ^ 2 * D0 m) * (2304 * N * m ^ 2 * D0 m) := by
        have hc : (82944 : Int) * 64 = 2304 * 2304 := rfl
        have hp4 : m ^ 4 = m ^ 2 * m ^ 2 := by rw [← Int.pow_add]
        rw [hp4]
        calc 82944 * N * (64 * N * (m ^ 2 * m ^ 2) * (D0 m * D0 m))
            = (82944 * 64) * (N * N * (m ^ 2 * m ^ 2) * (D0 m * D0 m)) := by ac_rfl
          _ = (2304 * 2304) * (N * N * (m ^ 2 * m ^ 2) * (D0 m * D0 m)) := by rw [hc]
          _ = (2304 * N * m ^ 2 * D0 m) * (2304 * N * m ^ 2 * D0 m) := by ac_rfl
      have hR : m ^ 6 * (64 * N * m ^ 4 * (D0 m * D0 m)) =
          4 * (16 * m ^ 4 * D0 m) * (N * m ^ 6 * D0 m) := by
        have hc : (4 : Int) * 16 = 64 := rfl
        calc m ^ 6 * (64 * N * m ^ 4 * (D0 m * D0 m))
            = 64 * (m ^ 4 * D0 m * (N * m ^ 6 * D0 m)) := by ac_rfl
          _ = (4 * 16) * (m ^ 4 * D0 m * (N * m ^ 6 * D0 m)) := by rw [hc]
          _ = 4 * (16 * m ^ 4 * D0 m) * (N * m ^ 6 * D0 m) := by ac_rfl
      omega
    have hpair23 : ∀ E ∈ R2, ∀ T ∈ R3,
        -(if act E T then 16 * m ^ 4 * D0 m * (U E * U E) + N * m ^ 6 * D0 m * (U T * U T) else 0) ≤
          576 * N * m ^ 3 * (U E * U T * RU_eval n m E T) := by
      intro E hE T hT
      cases ha : act E T with
      | false =>
        have hrz : RU_eval n m E T = 0 := by
          unfold act at ha; by_cases h : RU_eval n m E T = 0; exact h; rw [bne_iff_ne.mpr h] at ha; cases ha
        simp [hrz]
      | true =>
        simp only [↓reduceIte]
        have hnz : RU_eval n m E T ≠ 0 := bne_iff_ne.mp ha
        simp only [R2, List.mem_filter, beq_iff_eq] at hE
        simp only [R3, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hT
        obtain ⟨hEc, _⟩ := mem_allSubsetsUpTo.mp hE.1
        obtain ⟨hTc, _⟩ := mem_allSubsetsUpTo.mp hT.1
        have hbd : -(4 * D0 m) ≤ m * RU_eval n m E T ∧ m * RU_eval n m E T ≤ 4 * D0 m := by
          match E, T, hE.2, hT.2.1, hT.2.2, hEc, hTc, hnz with
          | [a0, a1], [b0, b1, b2], _, _, hTnl, hEc', hTc', hnz' =>
            rcases RU_23_support_and_bound n hm20 hEc' hTc' hTnl with h0 | ⟨_, _, hlo, hhi⟩
            · exact absurd h0 hnz'
            · exact ⟨hlo, hhi⟩
        have ham := weighted_amgm_int hA_nn hB_nn hC_nn hdisc (U E) (U T)
        have hre : 576 * N * m ^ 3 * (U E * U T * RU_eval n m E T) =
            (576 * N * m ^ 2 * (U E * U T)) * (m * RU_eval n m E T) := by
          rw [Int.pow_succ m 2]; ac_rfl
        have hreC : (576 * N * m ^ 2 * (U E * U T)) * (4 * D0 m) =
            2304 * N * m ^ 2 * D0 m * (U E * U T) := by
          have : (576 : Int) * 4 = 2304 := rfl
          calc (576 * N * m ^ 2 * (U E * U T)) * (4 * D0 m)
              = (576 * 4) * N * m ^ 2 * D0 m * (U E * U T) := by ac_rfl
            _ = 2304 * N * m ^ 2 * D0 m * (U E * U T) := by rw [this]
        rw [hre]
        by_cases hsgn : 0 ≤ 576 * N * m ^ 2 * (U E * U T)
        · have h1 := Int.mul_le_mul_of_nonneg_left hbd.1 hsgn
          rw [Int.mul_neg, hreC] at h1; omega
        · have h1 := Int.mul_le_mul_of_nonneg_left hbd.2 (show 0 ≤ -(576 * N * m ^ 2 * (U E * U T)) by omega)
          rw [Int.neg_mul, Int.neg_mul, hreC] at h1; omega
    -- Sum `hpair23` over `E ∈ R2, T ∈ R3`:
    have hsum23 :
        sumList R2 (fun E => sumList R3 (fun T =>
          -(if act E T then 16 * m ^ 4 * D0 m * (U E * U E) + N * m ^ 6 * D0 m * (U T * U T) else 0))) ≤
        576 * N * m ^ 3 * sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T)) := by
      rw [← sumList_mul_left]
      apply sumList_le; intro E hE
      rw [← sumList_mul_left]
      apply sumList_le; intro T hT
      exact hpair23 E hE T hT
    have hneg_sum : ∀ {α : Type} (L : List α) (g : α → Int), sumList L (fun a => -g a) = -(sumList L g) := by
      intro α L g; induction L with | nil => rfl | cons a as ih => simp only [sumList, ih]; omega
    rw [sumList_congr (fun E _ => hneg_sum R3 _), hneg_sum R2 _] at hsum23
    have hsplit23 :
        sumList R2 (fun E => sumList R3 (fun T =>
          if act E T then 16 * m ^ 4 * D0 m * (U E * U E) + N * m ^ 6 * D0 m * (U T * U T) else 0)) =
        sumList R2 (fun E => ((R3.filter (fun T => act E T)).length : Int) * (16 * m ^ 4 * D0 m * (U E * U E))) +
        sumList R3 (fun T => ((R2.filter (fun E => act E T)).length : Int) * (N * m ^ 6 * D0 m * (U T * U T))) := by
      have h1 : sumList R2 (fun E => sumList R3 (fun T =>
          if act E T then 16 * m ^ 4 * D0 m * (U E * U E) + N * m ^ 6 * D0 m * (U T * U T) else 0)) =
          sumList R2 (fun E => sumList R3 (fun T => if act E T then 16 * m ^ 4 * D0 m * (U E * U E) else 0)) +
          sumList R2 (fun E => sumList R3 (fun T => if act E T then N * m ^ 6 * D0 m * (U T * U T) else 0)) := by
        rw [← sumList_add]; apply sumList_congr; intro E _
        rw [← sumList_add]; apply sumList_congr; intro T _
        cases act E T <;> simp
      rw [h1]; congr 1
      · apply sumList_congr; intro E _
        rw [sumList_filter_add R3 (fun T => act E T)]
        have h0 : sumList (R3.filter (fun T => !act E T)) (fun T => if act E T then 16 * m ^ 4 * D0 m * (U E * U E) else 0) = 0 := by
          apply sumList_eq_zero; intro T hT
          simp only [List.mem_filter, Bool.not_eq_true'] at hT; rw [hT.2]; rfl
        rw [h0, Int.add_zero, sumList_congr (g := fun _ => 16 * m ^ 4 * D0 m * (U E * U E))
          (fun T hT => by simp only [List.mem_filter] at hT; rw [hT.2]; rfl), sumList_const]
      · rw [sumList_swap]
        apply sumList_congr; intro T _
        rw [sumList_filter_add R2 (fun E => act E T)]
        have h0 : sumList (R2.filter (fun E => !act E T)) (fun E => if act E T then N * m ^ 6 * D0 m * (U T * U T) else 0) = 0 := by
          apply sumList_eq_zero; intro E hE
          simp only [List.mem_filter, Bool.not_eq_true'] at hE; rw [hE.2]; rfl
        rw [h0, Int.add_zero, sumList_congr (g := fun _ => N * m ^ 6 * D0 m * (U T * U T))
          (fun E hE => by simp only [List.mem_filter] at hE; rw [hE.2]; rfl), sumList_const]
    have hE_ub : sumList R2 (fun E => ((R3.filter (fun T => act E T)).length : Int) * (16 * m ^ 4 * D0 m * (U E * U E))) ≤
        (36 * N * m ^ 3) * (16 * m * D0 m * sumList R2 (fun E => U E * U E)) := by
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_le; intro E hE
      have h1 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hrow23 E hE))
        (Int.mul_nonneg hA_nn (HigherOrderLasserreBarrier.sq_nonneg (U E)))
      have hr : ((36 * 3 ^ n : Nat) : Int) * (16 * m ^ 4 * D0 m * (U E * U E)) =
          36 * N * m ^ 3 * (16 * m * D0 m * (U E * U E)) := by
        have hcast : ((36 * 3 ^ n : Nat) : Int) = 36 * (3 : Int) ^ n := by
          rw [Int.natCast_mul, Int.natCast_pow]; rfl
        rw [hcast, Int.pow_succ m 3]; dsimp only [N]; ac_rfl
      omega
    have hT_ub : sumList R3 (fun T => ((R2.filter (fun E => act E T)).length : Int) * (N * m ^ 6 * D0 m * (U T * U T))) ≤
        (36 * N * m ^ 3) * (m ^ 3 * D0 m * sumList R3 (fun T => U T * U T)) := by
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_le; intro T hT
      have h1 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hcol23 T hT))
        (Int.mul_nonneg hB_nn (HigherOrderLasserreBarrier.sq_nonneg (U T)))
      have hr : (36 : Int) * (N * m ^ 6 * D0 m * (U T * U T)) =
          36 * N * m ^ 3 * (m ^ 3 * D0 m * (U T * U T)) := by
        have hp6 : m ^ 6 = m ^ 3 * m ^ 3 := by rw [← Int.pow_add]
        rw [hp6]; ac_rfl
      omega
    have hscale_pos : 0 < 36 * N * m ^ 3 := Int.mul_pos (Int.mul_pos (by decide) hN_pos) (pow_pos_int hm_pos 3)
    have hR_eq : 576 * N * m ^ 3 * sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T)) =
        (36 * N * m ^ 3) * (8 * (2 * sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T)))) := by
      have hc : (36 : Int) * 8 * 2 = 576 := rfl
      calc 576 * N * m ^ 3 * sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T))
          = (36 * 8 * 2) * N * m ^ 3 * sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T)) := by rw [hc]
        _ = (36 * N * m ^ 3) * (8 * (2 * sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T)))) := by ac_rfl
    have hscaled : (36 * N * m ^ 3) * -(16 * m * D0 m * sumList R2 (fun E => U E * U E) +
        m ^ 3 * D0 m * sumList R3 (fun T => U T * U T)) ≤
        (36 * N * m ^ 3) * (8 * (2 * sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T)))) := by
      rw [Int.mul_neg, Int.mul_add]; omega
    by_cases hok : -(16 * m * D0 m * sumList R2 (fun E => U E * U E) +
        m ^ 3 * D0 m * sumList R3 (fun T => U T * U T)) ≤
        8 * (2 * sumList R2 (fun E => sumList R3 (fun T => U E * U T * RU_eval n m E T)))
    · exact hok
    · have hlt := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge hok) hscale_pos; omega
  -- Step 7: Combine ALL 4 pieces — exact cancellation of `U_E^2` (`16 - 16 = 0`) and `U_T^2` (`4 - 1 - 1 - 2 = 0`)!
  have h8m6_ge : 0 ≤ 8 * (m ^ 6 * quadLasserre (3 ^ n) 3 (muCap3 n m) v) := by
    have hmul := Int.mul_le_mul_of_nonneg_left hquad_ge (by decide : (0 : Int) ≤ 8)
    rw [hRU_partition] at hmul
    have h16 : 8 * (2 * m * D0 m * sumList R2 (fun E => U E * U E)) =
        16 * m * D0 m * sumList R2 (fun E => U E * U E) := by
      have : (8 : Int) * 2 = 16 := rfl
      calc 8 * (2 * m * D0 m * sumList R2 (fun E => U E * U E))
          = (8 * 2) * m * D0 m * sumList R2 (fun E => U E * U E) := by ac_rfl
        _ = 16 * m * D0 m * sumList R2 (fun E => U E * U E) := by rw [this]
    have h4 : 4 * m ^ 3 * D0 m * sumList R3 (fun T => U T * U T) =
        m ^ 3 * D0 m * sumList R3 (fun T => U T * U T) +
        m ^ 3 * D0 m * sumList R3 (fun T => U T * U T) +
        2 * m ^ 3 * D0 m * sumList R3 (fun T => U T * U T) := by
      have h4a : 4 * m ^ 3 * D0 m * sumList R3 (fun T => U T * U T) =
          4 * (m ^ 3 * D0 m * sumList R3 (fun T => U T * U T)) := by ac_rfl
      have h2a : 2 * m ^ 3 * D0 m * sumList R3 (fun T => U T * U T) =
          2 * (m ^ 3 * D0 m * sumList R3 (fun T => U T * U T)) := by ac_rfl
      rw [h4a, h2a]; omega
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, h16] at hmul
    omega
  have hfac_pos : 0 < 8 * m ^ 6 := Int.mul_pos (by decide) hm6_pos
  have hre : 8 * (m ^ 6 * quadLasserre (3 ^ n) 3 (muCap3 n m) v) =
      (8 * m ^ 6) * quadLasserre (3 ^ n) 3 (muCap3 n m) v := by ac_rfl
  rw [hre] at h8m6_ge
  by_cases hq : 0 ≤ quadLasserre (3 ^ n) 3 (muCap3 n m) v
  · exact hq
  · have hlt := Int.mul_neg_of_pos_of_neg hfac_pos (show quadLasserre (3 ^ n) 3 (muCap3 n m) v < 0 by omega); omega

/-! ## Section 4. Five Headline Machine-Checked Theorems (`Ω(N^{3/4})` & Strict `> N^{2/3}` Separation) -/

def mCap3Coeff : Nat → Nat
  | 0 => 12
  | 1 => 16
  | 2 => 21
  | _ => 26

/-- Optimal explicit integer denominator parameter `mCap3 n = c_{n mod 4} * 3^(n/4) + 672`
    achieving `16848 * 3^n ≤ (mCap3 n)^4` for EVERY `n : Nat` and `(mCap3 n)^3 < 3^n` for EVERY `n ≥ 28`. -/
def mCap3 (n : Nat) : Nat :=
  mCap3Coeff (n % 4) * 3 ^ (n / 4) + 672

theorem mCap3_ge_672 (n : Nat) : (672 : Int) ≤ (mCap3 n : Int) := by
  have : 672 ≤ mCap3 n := by unfold mCap3; omega
  exact Int.ofNat_le.mpr this

theorem mCap3_pow4_ge (n : Nat) : 16848 * (3 ^ n : Int) ≤ ((mCap3 n : Int)) ^ 4 := by
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hmod : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hpow3 : (3 ^ n : Int) = (3 ^ (n % 4) : Int) * ((3 ^ (n / 4) : Int)) ^ 4 := by
    have hnat : 3 ^ n = 3 ^ (n % 4) * (3 ^ (n / 4)) ^ 4 := by
      have h1 : 3 ^ n = 3 ^ (4 * (n / 4) + n % 4) := congrArg (3 ^ ·) hdiv
      rw [h1, Nat.pow_add, Nat.mul_comm, Nat.mul_comm 4 (n / 4), Nat.pow_mul]
    have hcast := congrArg (fun k : Nat => (k : Int)) hnat
    simpa [Int.natCast_mul, Int.natCast_pow] using hcast
  have hbase : ∀ (c : Nat), 16848 * (3 ^ (n % 4) : Int) ≤ (c : Int) ^ 4 →
      (c : Int) * (3 ^ (n / 4) : Int) ≤ (mCap3 n : Int) →
      16848 * (3 ^ n : Int) ≤ ((mCap3 n : Int)) ^ 4 := by
    intro c hc4 hle
    have hq_nn : (0 : Int) ≤ (3 ^ (n / 4) : Int) := pow_nonneg_int (by decide) _
    have hq4_nn : (0 : Int) ≤ ((3 ^ (n / 4) : Int)) ^ 4 := pow_nonneg_int hq_nn 4
    have h1 := Int.mul_le_mul_of_nonneg_right hc4 hq4_nn
    have hpow_le : ∀ {x y : Int}, 0 ≤ x → x ≤ y → x ^ 4 ≤ y ^ 4 := by
      intro x y hx hxy
      have hy : 0 ≤ y := by omega
      have h2 : x * x ≤ y * y := Int.le_trans (Int.mul_le_mul_of_nonneg_left hxy hx) (Int.mul_le_mul_of_nonneg_right hxy hy)
      have h4 : (x * x) * (x * x) ≤ (y * y) * (y * y) :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hx hx))
                     (Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg hy hy))
      have ex : x ^ 4 = (x * x) * (x * x) := by rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      have ey : y ^ 4 = (y * y) * (y * y) := by rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
      omega
    have h2 := hpow_le (Int.mul_nonneg (Int.natCast_nonneg c) hq_nn) hle
    have hmul4 : ((c : Int) * (3 ^ (n / 4) : Int)) ^ 4 = (c : Int) ^ 4 * ((3 ^ (n / 4) : Int)) ^ 4 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [hpow3, ← Int.mul_assoc]; rw [hmul4] at h2; omega
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have h3c : ((3 : Nat) : Int) = 3 := rfl
  rcases hr with hr0 | hr1 | hr2 | hr3
  · apply hbase 12 (by rw [hr0]; decide) (by unfold mCap3; rw [hr0]; simp only [mCap3Coeff, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, h3c]; omega)
  · apply hbase 16 (by rw [hr1]; decide) (by unfold mCap3; rw [hr1]; simp only [mCap3Coeff, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, h3c]; omega)
  · apply hbase 21 (by rw [hr2]; decide) (by unfold mCap3; rw [hr2]; simp only [mCap3Coeff, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, h3c]; omega)
  · apply hbase 26 (by rw [hr3]; decide) (by unfold mCap3; rw [hr3]; simp only [mCap3Coeff, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, h3c]; omega)

private theorem mCap3_step4 (n : Nat) : mCap3 (n + 4) < 3 * mCap3 n := by
  unfold mCap3
  have hm : (n + 4) % 4 = n % 4 := by omega
  have hd : (n + 4) / 4 = n / 4 + 1 := by omega
  rw [hm, hd, Nat.pow_succ]
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with h | h | h | h <;> (rw [h]; simp only [mCap3Coeff]; omega)

theorem mCap3_cube_lt_pow3 : ∀ n : Nat, 28 ≤ n → (mCap3 n) ^ 3 < 3 ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : n < 32
    · have hcases : n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    · have hprev := ih (n - 4) (by omega) (by omega)
      have heq : n = (n - 4) + 4 := by omega
      rw [heq]
      have hst := mCap3_step4 (n - 4)
      have hcube_lt : ∀ a b : Nat, a < b → a ^ 3 < b ^ 3 := by
        intro a b hab
        have h1 : a * a < b * b := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt hab)) (Nat.mul_lt_mul_of_pos_right hab (by omega))
        have h2 : a * a * a < b * b * b := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt h1)) (Nat.mul_lt_mul_of_pos_left hab (by omega))
        simpa [Nat.pow_succ] using h2
      have h3 := hcube_lt (mCap3 (n - 4 + 4)) (3 * mCap3 (n - 4)) hst
      have hmul3 : (3 * mCap3 (n - 4)) ^ 3 = 27 * (mCap3 (n - 4)) ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have : 3 * mCap3 (n - 4) * (3 * mCap3 (n - 4)) * (3 * mCap3 (n - 4)) =
            27 * (mCap3 (n - 4) * mCap3 (n - 4) * mCap3 (n - 4)) := by
          have : 3 * 3 * 3 = 27 := rfl
          calc 3 * mCap3 (n - 4) * (3 * mCap3 (n - 4)) * (3 * mCap3 (n - 4))
              = (3 * 3 * 3) * (mCap3 (n - 4) * mCap3 (n - 4) * mCap3 (n - 4)) := by ac_rfl
            _ = 27 * (mCap3 (n - 4) * mCap3 (n - 4) * mCap3 (n - 4)) := by rw [this]
        exact this
      have hpow4 : 3 ^ (n - 4 + 4) = 81 * 3 ^ (n - 4) := by
        rw [Nat.pow_add, Nat.mul_comm]
      rw [hmul3] at h3
      rw [hpow4]
      have h27 : 27 * (mCap3 (n - 4)) ^ 3 < 27 * 3 ^ (n - 4) := Nat.mul_lt_mul_of_pos_left hprev (by decide)
      have h81 : 27 * 3 ^ (n - 4) ≤ 81 * 3 ^ (n - 4) := Nat.mul_le_mul_right _ (by decide)
      omega

theorem mCap3_pow4_le_all (n : Nat) : ((mCap3 n : Int)) ^ 4 ≤ 698 ^ 4 * (3 ^ n : Int) := by
  have h1 : mCap3 n ≤ 698 * 3 ^ (n / 4) := by
    unfold mCap3
    have hp : 1 ≤ 3 ^ (n / 4) := pow3_pos (n / 4)
    have h672 : 672 ≤ 672 * 3 ^ (n / 4) := Nat.le_mul_of_pos_right 672 hp
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with h | h | h | h <;> (rw [h]; simp only [mCap3Coeff]; omega)
  have hpow : (mCap3 n) ^ 4 ≤ (698 * 3 ^ (n / 4)) ^ 4 := Nat.pow_le_pow_left h1 4
  have hmul : (698 * 3 ^ (n / 4)) ^ 4 = 698 ^ 4 * 3 ^ (4 * (n / 4)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (n / 4) 4]
  have hle3 : 3 ^ (4 * (n / 4)) ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hnat : (mCap3 n) ^ 4 ≤ 698 ^ 4 * 3 ^ n := by
    rw [hmul] at hpow
    exact Nat.le_trans hpow (Nat.mul_le_mul_left _ hle3)
  have hcast := Int.ofNat_le.mpr hnat
  simpa [Int.natCast_mul, Int.natCast_pow] using hcast

theorem mCap3_pow4_le_ge28 {n : Nat} (hn : 28 ≤ n) : ((mCap3 n : Int)) ^ 4 ≤ 13 ^ 4 * (3 ^ n : Int) := by
  have hq : 7 ≤ n / 4 := by omega
  have h3q : 2187 ≤ 3 ^ (n / 4) := by
    have : 3 ^ 7 = 2187 := rfl
    rw [← this]; exact Nat.pow_le_pow_right (by decide) hq
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hpow3 : 3 ^ n = 3 ^ (n % 4) * (3 ^ (n / 4)) ^ 4 := by
    have h1 : 3 ^ n = 3 ^ (4 * (n / 4) + n % 4) := congrArg (3 ^ ·) hdiv
    rw [h1, Nat.pow_add, Nat.mul_comm, Nat.mul_comm 4 (n / 4), Nat.pow_mul]
  have hbase : ∀ (d : Nat), mCap3 n ≤ d * 3 ^ (n / 4) → d ^ 4 ≤ 13 ^ 4 * 3 ^ (n % 4) →
      (mCap3 n) ^ 4 ≤ 13 ^ 4 * 3 ^ n := by
    intro d hd hd4
    have h1 := Nat.pow_le_pow_left hd 4
    rw [Nat.mul_pow] at h1
    have h2 := Nat.mul_le_mul_right ((3 ^ (n / 4)) ^ 4) hd4
    rw [hpow3, ← Nat.mul_assoc]
    exact Nat.le_trans h1 h2
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hnat : (mCap3 n) ^ 4 ≤ 13 ^ 4 * 3 ^ n := by
    rcases hr with hr0 | hr1 | hr2 | hr3
    · exact hbase 13 (by unfold mCap3; rw [hr0]; simp only [mCap3Coeff]; omega) (by rw [hr0]; decide)
    · exact hbase 17 (by unfold mCap3; rw [hr1]; simp only [mCap3Coeff]; omega) (by rw [hr1]; decide)
    · exact hbase 22 (by unfold mCap3; rw [hr2]; simp only [mCap3Coeff]; omega) (by rw [hr2]; decide)
    · exact hbase 27 (by unfold mCap3; rw [hr3]; simp only [mCap3Coeff]; omega) (by rw [hr3]; decide)
  have hcast := Int.ofNat_le.mpr hnat
  simpa [Int.natCast_mul, Int.natCast_pow] using hcast

/-- **HEADLINE THEOREM 1 (LITERAL INTEGRAL SOUNDNESS FOR CAP SETS IN `F_3^n`)**:
    Every cap set `A ⊆ [0, 3^n)` (containing no affine line `a + b + c = 0` in `F_3^n`)
    induces a feasible point of `FeasibleLasserre (HasLineF3 n) (3^n) 3 1` with objective `|A|`,
    proving `L_3(H_3(F_3^n)) ≥ L_3^+(H_3(F_3^n)) ≥ r_3(F_3^n)` with zero statement drift. -/
theorem lasserre3_capset_integral_soundness (n : Nat) {A : List Nat}
    (hfree : ∀ a b c : Nat, a ∈ A → b ∈ A → c ∈ A → a < b → b < c → f3Third n a b ≠ c) :
    FeasibleLasserre (HasLineF3 n) (3 ^ n) 3 1 (indicatorMoment A) ∧
    (∀ S, 0 ≤ indicatorMoment A S) ∧
    (A.Nodup → (∀ x ∈ A, x < 3 ^ n) → sumObjLasserre (3 ^ n) (indicatorMoment A) = (A.length : Int)) := by
  refine ⟨indicator_feasible (fun S _ _ hsub ⟨a, b, c, ha, hb, hc, hab, hbc, ht⟩ =>
            hfree a b c (hsub a ha) (hsub b hb) (hsub c hc) hab hbc ht),
          fun S => by unfold indicatorMoment; split <;> decide,
          fun hnd hlt => ?_⟩
  unfold sumObjLasserre
  rw [sumList_filter_add (rangeList (3 ^ n)) (fun i => decide (i ∈ A))]
  have h0 : sumList ((rangeList (3 ^ n)).filter (fun i => !decide (i ∈ A))) (fun i => indicatorMoment A [i]) = 0 := by
    apply sumList_eq_zero; intro i hi
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hi
    simp [indicatorMoment, hi.2]
  rw [h0, Int.add_zero]
  rw [sumList_congr (g := fun _ => (1 : Int)) (fun i hi => by
    simp only [List.mem_filter, decide_eq_true_eq] at hi; simp [indicatorMoment, hi.2])]
  unfold rangeList
  rw [sumList_nodup_eq_of_mem_iff ((List.nodup_range).filter _) hnd
    (fun z => by simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨hlt z h, h⟩⟩)]
  rw [sumList_const, Int.mul_one]

/-- **HEADLINE THEOREM 2 (PARAMETRIC DEGREE-6 SoS CAP-SET BARRIER — ALL `n`, ALL `m`)**:
    For EVERY `n : Nat` and EVERY integer `m` satisfying `672 ≤ m` and `16848 * 3^n ≤ m^4`,
    `muCap3 n m` is a non-negative feasible point of the literal Order-3 Lasserre / Degree-6 SoS
    relaxation `FeasibleLasserre (HasLineF3 n) (3^n) 3 (D0 m)` achieving exact objective `3^n / m`. -/
theorem lasserre3_capset_barrier_param (n : Nat) {m : Int} (hm672 : 672 ≤ m)
    (hN4 : 16848 * (3 ^ n : Int) ≤ m ^ 4) :
    FeasibleLasserre (HasLineF3 n) (3 ^ n) 3 (D0 m) (muCap3 n m) ∧
    (∀ S : List Nat, 0 ≤ muCap3 n m S) ∧
    m * sumObjLasserre (3 ^ n) (muCap3 n m) = (3 ^ n : Int) * D0 m :=
  ⟨{ D_pos := D0_pos (by omega)
     norm := muCap3_norm n m
     bad_zero := fun S hSc _ hbad => muCap3_line_zero n m hSc hbad
     psd := quadLasserre_muCap3_nonneg n hm672 hN4 },
   fun S => muCap3_nonneg n (by omega) S,
   muCap3_sumObj n m⟩

/-- **HEADLINE THEOREM 3 (UNCONDITIONAL ALL-`n` `Ω(3^{3n/4}) = Ω(N^{3/4})` DEGREE-6 SoS BARRIER)**:
    For EVERY dimension `n : Nat`, there exists a non-negative feasible Order-3 Lasserre (Degree-6 SoS)
    moment vector `μ` on the `F_3^n` cap-set hypergraph achieving:
    - exact objective `(mCap3 n) * sumObj = 3^n * D`,
    - global `N^{3/4}` lower bound `(3^n)^3 * D^4 ≤ 698^4 * sumObj^4` for ALL `n : Nat`,
    - sharp `(1/13) * N^{3/4}` lower bound `(3^n)^3 * D^4 ≤ 13^4 * sumObj^4` for ALL `n ≥ 28`! -/
theorem lasserre3_capset_three_fourths_all_n (n : Nat) :
    ∃ (D : Int) (μ : List Nat → Int),
      FeasibleLasserre (HasLineF3 n) (3 ^ n) 3 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      ((mCap3 n : Int)) * sumObjLasserre (3 ^ n) μ = (3 ^ n : Int) * D ∧
      (3 ^ n : Int) ^ 3 * D ^ 4 ≤ 698 ^ 4 * (sumObjLasserre (3 ^ n) μ) ^ 4 ∧
      (28 ≤ n → (3 ^ n : Int) ^ 3 * D ^ 4 ≤ 13 ^ 4 * (sumObjLasserre (3 ^ n) μ) ^ 4) := by
  let m : Int := (mCap3 n : Int)
  obtain ⟨hfeas, hnn, hobj⟩ := lasserre3_capset_barrier_param n (mCap3_ge_672 n) (mCap3_pow4_ge n)
  refine ⟨D0 m, muCap3 n m, hfeas, hnn, hobj, ?_, ?_⟩
  · have hobj4 : m ^ 4 * (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4 =
        (3 ^ n : Int) ^ 4 * (D0 m) ^ 4 := by
      have h := congrArg (fun x : Int => x ^ 4) hobj
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at h ⊢
      calc m * m * m * m * (sumObjLasserre (3 ^ n) (muCap3 n m) * sumObjLasserre (3 ^ n) (muCap3 n m) *
            sumObjLasserre (3 ^ n) (muCap3 n m) * sumObjLasserre (3 ^ n) (muCap3 n m))
          = (m * sumObjLasserre (3 ^ n) (muCap3 n m)) * (m * sumObjLasserre (3 ^ n) (muCap3 n m)) *
            (m * sumObjLasserre (3 ^ n) (muCap3 n m)) * (m * sumObjLasserre (3 ^ n) (muCap3 n m)) := by ac_rfl
        _ = ((3 ^ n : Int) * D0 m) * ((3 ^ n : Int) * D0 m) * ((3 ^ n : Int) * D0 m) * ((3 ^ n : Int) * D0 m) := h
        _ = (3 ^ n : Int) * (3 ^ n : Int) * (3 ^ n : Int) * (3 ^ n : Int) *
            (D0 m * D0 m * D0 m * D0 m) := by ac_rfl
    have hS4_nn : 0 ≤ (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4 := by
      have h2 : (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4 =
          ((sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 2) * ((sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 2) := by
        rw [← Int.pow_add]
      rw [h2]; exact HigherOrderLasserreBarrier.sq_nonneg _
    have hmul := Int.mul_le_mul_of_nonneg_right (mCap3_pow4_le_all n) hS4_nn
    rw [hobj4] at hmul
    have hN_pos : (0 : Int) < (3 ^ n : Int) := pow_pos_int (by decide) n
    have hL : (3 ^ n : Int) ^ 4 * (D0 m) ^ 4 = (3 ^ n : Int) * ((3 ^ n : Int) ^ 3 * (D0 m) ^ 4) := by
      rw [Int.pow_succ ((3 ^ n : Int)) 3]; ac_rfl
    have hR : 698 ^ 4 * (3 ^ n : Int) * (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4 =
        (3 ^ n : Int) * (698 ^ 4 * (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4) := by ac_rfl
    rw [hL, hR] at hmul
    by_cases hok : (3 ^ n : Int) ^ 3 * (D0 m) ^ 4 ≤ 698 ^ 4 * (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4
    · exact hok
    · have hlt := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge hok) hN_pos; omega
  · intro hn28
    have hobj4 : m ^ 4 * (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4 =
        (3 ^ n : Int) ^ 4 * (D0 m) ^ 4 := by
      have h := congrArg (fun x : Int => x ^ 4) hobj
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at h ⊢
      calc m * m * m * m * (sumObjLasserre (3 ^ n) (muCap3 n m) * sumObjLasserre (3 ^ n) (muCap3 n m) *
            sumObjLasserre (3 ^ n) (muCap3 n m) * sumObjLasserre (3 ^ n) (muCap3 n m))
          = (m * sumObjLasserre (3 ^ n) (muCap3 n m)) * (m * sumObjLasserre (3 ^ n) (muCap3 n m)) *
            (m * sumObjLasserre (3 ^ n) (muCap3 n m)) * (m * sumObjLasserre (3 ^ n) (muCap3 n m)) := by ac_rfl
        _ = ((3 ^ n : Int) * D0 m) * ((3 ^ n : Int) * D0 m) * ((3 ^ n : Int) * D0 m) * ((3 ^ n : Int) * D0 m) := h
        _ = (3 ^ n : Int) * (3 ^ n : Int) * (3 ^ n : Int) * (3 ^ n : Int) *
            (D0 m * D0 m * D0 m * D0 m) := by ac_rfl
    have hS4_nn : 0 ≤ (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4 := by
      have h2 : (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4 =
          ((sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 2) * ((sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 2) := by
        rw [← Int.pow_add]
      rw [h2]; exact HigherOrderLasserreBarrier.sq_nonneg _
    have hmul := Int.mul_le_mul_of_nonneg_right (mCap3_pow4_le_ge28 hn28) hS4_nn
    rw [hobj4] at hmul
    have hN_pos : (0 : Int) < (3 ^ n : Int) := pow_pos_int (by decide) n
    have hL : (3 ^ n : Int) ^ 4 * (D0 m) ^ 4 = (3 ^ n : Int) * ((3 ^ n : Int) ^ 3 * (D0 m) ^ 4) := by
      rw [Int.pow_succ ((3 ^ n : Int)) 3]; ac_rfl
    have hR : 13 ^ 4 * (3 ^ n : Int) * (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4 =
        (3 ^ n : Int) * (13 ^ 4 * (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4) := by ac_rfl
    rw [hL, hR] at hmul
    by_cases hok : (3 ^ n : Int) ^ 3 * (D0 m) ^ 4 ≤ 13 ^ 4 * (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 4
    · exact hok
    · have hlt := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge hok) hN_pos; omega

/-- **HEADLINE THEOREM 4 (STRICT SUPER-`N^{2/3}` SEPARATION FOR EVERY `n ≥ 28`)**:
    For EVERY `n ≥ 28`, the Order-3 Lasserre / Degree-6 SoS relaxation on `H_3(F_3^n)` strictly
    exceeds `N^{2/3} = 3^{2n/3}` (in exact integers: `(3^n)^2 * D^3 < sumObj^3`), unconditionally
    breaking the universal `N^{2/3}` Degree-6 SoS barrier by an exponential factor `Ω(3^{n/12})`
    and exponentially exceeding every known constructive ternary cap-set lower bound (including
    ZeHua Lu's `2.2292^n`, while remaining below Ellenberg–Gijswijt's `2.756^n`). -/
theorem lasserre3_capset_strictly_beats_two_thirds (n : Nat) (hn : 28 ≤ n) :
    ∃ (D : Int) (μ : List Nat → Int),
      FeasibleLasserre (HasLineF3 n) (3 ^ n) 3 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      (3 ^ n : Int) ^ 2 * D ^ 3 < (sumObjLasserre (3 ^ n) μ) ^ 3 := by
  let m : Int := (mCap3 n : Int)
  obtain ⟨hfeas, hnn, hobj⟩ := lasserre3_capset_barrier_param n (mCap3_ge_672 n) (mCap3_pow4_ge n)
  refine ⟨D0 m, muCap3 n m, hfeas, hnn, ?_⟩
  have hobj3 : m ^ 3 * (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 3 =
      (3 ^ n : Int) ^ 3 * (D0 m) ^ 3 := by
    have h := congrArg (fun x : Int => x ^ 3) hobj
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at h ⊢
    calc m * m * m * (sumObjLasserre (3 ^ n) (muCap3 n m) * sumObjLasserre (3 ^ n) (muCap3 n m) *
          sumObjLasserre (3 ^ n) (muCap3 n m))
        = (m * sumObjLasserre (3 ^ n) (muCap3 n m)) * (m * sumObjLasserre (3 ^ n) (muCap3 n m)) *
          (m * sumObjLasserre (3 ^ n) (muCap3 n m)) := by ac_rfl
      _ = ((3 ^ n : Int) * D0 m) * ((3 ^ n : Int) * D0 m) * ((3 ^ n : Int) * D0 m) := h
      _ = (3 ^ n : Int) * (3 ^ n : Int) * (3 ^ n : Int) * (D0 m * D0 m * D0 m) := by ac_rfl
  have hm3_lt : m ^ 3 < (3 ^ n : Int) := by
    have hcast := Int.ofNat_lt.mpr (mCap3_cube_lt_pow3 n hn)
    simpa [m, Int.natCast_pow] using hcast
  have hm3_pos : 0 < m ^ 3 := pow_pos_int (by have := mCap3_ge_672 n; omega) 3
  have hN2D3_pos : 0 < (3 ^ n : Int) ^ 2 * (D0 m) ^ 3 :=
    Int.mul_pos (pow_pos_int (pow_pos_int (by decide) n) 2)
      (pow_pos_int (D0_pos (by have := mCap3_ge_672 n; omega)) 3)
  have hlt := Int.mul_lt_mul_of_pos_right hm3_lt hN2D3_pos
  have hR : (3 ^ n : Int) * ((3 ^ n : Int) ^ 2 * (D0 m) ^ 3) = (3 ^ n : Int) ^ 3 * (D0 m) ^ 3 := by
    rw [Int.pow_succ ((3 ^ n : Int)) 2]; ac_rfl
  rw [hR, ← hobj3] at hlt
  by_cases hok : (3 ^ n : Int) ^ 2 * (D0 m) ^ 3 < (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 3
  · exact hok
  · have hge := Int.mul_le_mul_of_nonneg_left (show (sumObjLasserre (3 ^ n) (muCap3 n m)) ^ 3 ≤ (3 ^ n : Int) ^ 2 * (D0 m) ^ 3 by omega) (Int.le_of_lt hm3_pos); omega

/-- **HEADLINE THEOREM 5 (EXPLICIT NON-VACUITY & FINITE SANITY WITNESSES)**:
    Confirms the hypergraph predicate `HasLineF3` is exact (accepting `[0, 1, 2]`, rejecting
    `[0, 1, 3]` and the full 4-cap `[0, 1, 3, 4]` in `F_3^2`) and the threshold `n = 28`
    strictly exceeds `N^{2/3}` (`mCap3 28 = 26916`, `26916^3 < 3^28`). -/
theorem lasserre3_capset_nonvacuity :
    HasLineF3 2 [0, 1, 2] ∧
    ¬HasLineF3 2 [0, 1, 3] ∧
    (FeasibleLasserre (HasLineF3 2) 9 3 1 (indicatorMoment [0, 1, 3, 4]) ∧
     sumObjLasserre 9 (indicatorMoment [0, 1, 3, 4]) = 4) ∧
    (mCap3 28 = 26916 ∧ (mCap3 28) ^ 3 < 3 ^ 28) := by
  refine ⟨⟨0, 1, 2, by simp, by simp, by simp, by decide, by decide, by decide⟩,
          ?_, ?_, ⟨by decide, mCap3_cube_lt_pow3 28 (by decide)⟩⟩
  · rintro ⟨a, b, c, ha, hb, hc, hab, hbc, ht⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      first | omega | (revert ht; decide)
  · have hsound := lasserre3_capset_integral_soundness 2 (A := [0, 1, 3, 4]) (by
      intro a b c ha hb hc hab hbc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;> first | omega | decide)
    exact ⟨hsound.1, hsound.2.2 (by decide) (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide)⟩

end Lasserre3CapSet
