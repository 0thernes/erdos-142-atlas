-- SPDX-License-Identifier: Apache-2.0
import ProductPotentialTransfer
import TiltedTowerTheory

/-!
# Rounding rational tower potentials to grid potentials (H-disc), and the base species `F_1`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Zero-Mathlib Lean 4.35.0. No proof placeholders, no `native_decide`, no new axioms.

## What is proved (kernel-checked, standard axioms only)
* `rational_potential_discretizes` (H-disc, general): if `R ⊆ [0,1)^d` carries a bounded
  rational potential `HasPotential d R M f` (the notion used by `tilted_potential_preservation`
  and `multispecies_potential_step`), then for every `q ≥ 1` and every list `S` of grid
  vectors `v ∈ [0,q)^d` with `v/q ∈ R`, `h(v) = ⌊q² f(v/q)⌋` is a discrete potential on `S`
  (`HasDiscretePotential q 1 ⌊q² M⌋ S h`): slack `1`, bound `⌊q² M⌋ = O(q²)`, explicit.
  Mod-`q` midpoints of grid vectors are exactly mod-1 3-APs of `v/q` (`cong_gridPt`), and
  `dsq x z = q² ‖x/q - z/q‖²` exactly (`dsq_cast`).
* `rational_potential_block_family` / `rational_potential_transfer`: so `BlockPotentialFamily`
  holds for any such `R` with `L q` = any explicit lattice-point lower bound, and
  `N (L q)^k ≤ (k ⌊q²M⌋/W + 1)(q^{kd} r 3 N)` follows unconditionally.
* `f1_potential`, `f1_block_family`, `f1_floor_transfer`: the tower's base species
  `F_1 = {u : ⟨u⟩ < 1/4}` (dimension 1) has potential `2⟨u⟩²` with `M = 1/8`, explicit lattice
  count `2⌊q/4⌋ ≥ q/2 - 2` (`vol F_1 = 1/2`), and hence the unconditional inequality
  `N (2⌊q/4⌋)^k ≤ (k ⌊q²/8⌋/W + 1)(q^k r 3 N)`.
* `r3_100000_ge_7`: the concrete instance `7 ≤ r 3 100000` (weak; a non-vacuity check).

## What is NOT proved here
* Rational potentials on the tower floors of dimension `≥ 2`. `multispecies_potential_step`
  needs `HasPotential` on the previous floors; no `HasPotential` for the 2-dimensional base
  block `EBlock (2/5)` (or a thinned version) exists in the atlas. Open (H-base).
* The lattice-point count of the floors of dimension `≥ 2`, `L q ≥ q^d vol - O(q^{d-1})`.
  Open (H-count, `d ≥ 2`).
* (H-spec) and (H-asymp) of `BehrendTransferHypotheses`. Untouched.
`F_1` has density `1/2`, the Behrend density, so `f1_floor_transfer` is a Behrend-type
inequality (exponent `2√(2 ln 2) ≈ 2.355`). It does not prove, and is not evidence for,
`C' < 2.15549`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RationalPotentialDiscretization

open Erdos142Patched BehrendDigitTransfer GreenWolfFiniteTransfer PotentialWindowTransfer
  BehrendTransferHypotheses ProductPotentialTransfer
open TiltedReducibleTower (Torus InTorus Cong3AP Cong3AP1 normSq HasPotential InUnit halfMod F1Set)

/-- The grid point `v ∈ [0,q)^d` viewed as the torus point `v / q ∈ [0,1)^d`. -/
def gridPt (q d : Nat) (v : List Nat) : Torus d :=
  fun i => ((v.getD i.val 0 : Nat) : Rat) / (q : Rat)

theorem foldl_add_eq {d : Nat} (g : Fin d → Rat) : ∀ (l : List (Fin d)) (a : Rat),
    l.foldl (fun acc i => acc + g i) a = a + (l.map g).sum := by
  intro l
  induction l with
  | nil => intro a; simp; exact (Rat.add_zero a).symm
  | cons i l ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; grind

theorem normSq_eq_sum {d : Nat} (x z : Torus d) :
    normSq x z = ((List.finRange d).map (fun i => (x i - z i) * (x i - z i))).sum := by
  unfold normSq; rw [foldl_add_eq]; grind

theorem gridPt_succ (q n a : Nat) (x : List Nat) (i : Fin n) :
    gridPt q (n + 1) (a :: x) i.succ = gridPt q n x i := by
  simp [gridPt]

theorem gridPt_zero (q n a : Nat) (x : List Nat) :
    gridPt q (n + 1) (a :: x) 0 = (a : Rat) / (q : Rat) := by
  simp [gridPt]

theorem normSq_gridPt_cons (q n a c : Nat) (x z : List Nat) :
    normSq (gridPt q (n + 1) (a :: x)) (gridPt q (n + 1) (c :: z)) =
      ((a : Rat) / q - (c : Rat) / q) * ((a : Rat) / q - (c : Rat) / q) +
        normSq (gridPt q n x) (gridPt q n z) := by
  rw [normSq_eq_sum, normSq_eq_sum, List.finRange_succ, List.map_cons, List.sum_cons,
    List.map_map]
  simp only [Function.comp_def, gridPt_succ, gridPt_zero]

theorem coord_cast (q a c : Nat) (hq : (q : Rat) ≠ 0) :
    (((a - c) * (a - c) + (c - a) * (c - a) : Nat) : Rat) =
      (q : Rat) * q * (((a : Rat) / q - (c : Rat) / q) * ((a : Rat) / q - (c : Rat) / q)) := by
  have key : (q : Rat) * q * (((a : Rat) / q - (c : Rat) / q) * ((a : Rat) / q - (c : Rat) / q))
      = ((a : Rat) - c) * ((a : Rat) - c) := by
    have e1 : (a : Rat) / q * q = a := Rat.div_mul_cancel hq
    have e2 : (c : Rat) / q * q = c := Rat.div_mul_cancel hq
    grind
  rw [key]
  rcases Nat.le_total a c with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h, show a + t - a = t by omega]
    simp only [Nat.zero_mul, Nat.zero_add, Rat.natCast_mul, Rat.natCast_add]
    grind
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h, show c + t - c = t by omega]
    simp only [Nat.zero_mul, Nat.add_zero, Rat.natCast_mul, Rat.natCast_add]
    grind

theorem dsq_cast {q : Nat} (hq : (q : Rat) ≠ 0) : ∀ (n : Nat) (x z : List Nat),
    x.length = n → z.length = n →
    ((dsq x z : Nat) : Rat) = (q : Rat) * q * normSq (gridPt q n x) (gridPt q n z) := by
  intro n
  induction n with
  | zero =>
    intro x z hx hz
    rw [List.length_eq_zero_iff] at hx hz; subst hx; subst hz
    simp [dsq, normSq]
  | succ n ih =>
    intro x z hx hz
    cases x with
    | nil => simp at hx
    | cons a x =>
      cases z with
      | nil => simp at hz
      | cons c z =>
        simp only [dsq]
        rw [Rat.natCast_add]
        rw [normSq_gridPt_cons, coord_cast q a c hq, ih x z (by simpa using hx) (by simpa using hz)]
        grind


/-! ## Section 2. Mod-`q` midpoints become mod-1 3-APs; grid points lie in the torus -/

theorem div_nonneg_nat (a q : Nat) (hq : 0 < q) : 0 ≤ (a : Rat) / q := by
  have h1 : (0 : Rat) < q := Rat.natCast_pos.2 hq
  exact Rat.not_lt.1 (fun hlt => by rw [Rat.div_lt_iff h1] at hlt; grind)

theorem div_lt_one_nat (a q : Nat) (hq : 0 < q) (h : a < q) : (a : Rat) / q < 1 := by
  have h1 : (0 : Rat) < q := Rat.natCast_pos.2 hq
  have h2 : (a : Rat) < q := Rat.natCast_lt_natCast.2 h
  rw [Rat.div_lt_iff h1]; grind

theorem mod_mid_cases {q a b c : Nat} (hq : 0 < q) (ha : a < q) (hb : b < q) (hc : c < q)
    (h : (a + c) % q = (2 * b) % q) : a + c = 2 * b ∨ a + c = 2 * b + q ∨ a + c + q = 2 * b := by
  have h1 := Nat.div_add_mod (a + c) q
  have h2 := Nat.div_add_mod (2 * b) q
  have k1 : (a + c) / q < 2 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  have k2 : (2 * b) / q < 2 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  generalize (a + c) / q = t1 at h1 k1
  generalize (2 * b) / q = t2 at h2 k2
  generalize (a + c) % q = r1 at h h1
  generalize (2 * b) % q = r2 at h h2
  subst h
  rcases (show t1 = 0 ∨ t1 = 1 by omega) with rfl | rfl <;>
    rcases (show t2 = 0 ∨ t2 = 1 by omega) with rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add] at h1 h2 <;> omega

theorem cong1_of_mod {q a b c : Nat} (hq : 0 < q) (ha : a < q) (hb : b < q) (hc : c < q)
    (h : (a + c) % q = (2 * b) % q) :
    Cong3AP1 ((a : Rat) / q) ((b : Rat) / q) ((c : Rat) / q) := by
  have hq' : (q : Rat) ≠ 0 := by have := Rat.natCast_pos.2 hq; grind
  unfold Cong3AP1
  rcases mod_mid_cases hq ha hb hc h with e | e | e
  · have e' := congrArg (fun n : Nat => (n : Rat)) e
    simp only [Rat.natCast_add, Rat.natCast_mul] at e'
    left; grind
  · have e' := congrArg (fun n : Nat => (n : Rat)) e
    simp only [Rat.natCast_add, Rat.natCast_mul] at e'
    right; left; grind
  · have e' := congrArg (fun n : Nat => (n : Rat)) e
    simp only [Rat.natCast_add, Rat.natCast_mul] at e'
    right; right; grind

theorem cong_gridPt {q : Nat} (hq : 0 < q) : ∀ (n : Nat) (x y z : List Nat),
    x.length = n → y.length = n → z.length = n →
    DigitsLt q x → DigitsLt q y → DigitsLt q z → ModMid q x y z →
    Cong3AP (gridPt q n x) (gridPt q n y) (gridPt q n z) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ i; exact i.elim0
  | succ n ih =>
    intro x y z hx hy hz dx dy dz hm
    cases x with
    | nil => simp at hx
    | cons a x =>
      cases y with
      | nil => simp at hy
      | cons b y =>
        cases z with
        | nil => simp at hz
        | cons c z =>
          obtain ⟨h1, h2⟩ := hm
          intro i
          match i with
          | ⟨0, _⟩ =>
            simp only [gridPt, List.getD_cons_zero]
            exact cong1_of_mod hq (dx a (List.mem_cons_self ..)) (dy b (List.mem_cons_self ..))
              (dz c (List.mem_cons_self ..)) h1
          | ⟨k + 1, hk⟩ =>
            have := ih x y z (by simpa using hx) (by simpa using hy) (by simpa using hz)
              (fun u hu => dx u (List.mem_cons_of_mem a hu))
              (fun u hu => dy u (List.mem_cons_of_mem b hu))
              (fun u hu => dz u (List.mem_cons_of_mem c hu)) h2 ⟨k, by omega⟩
            simpa [gridPt] using this

theorem inTorus_gridPt {q : Nat} (hq : 0 < q) : ∀ (n : Nat) (x : List Nat),
    x.length = n → DigitsLt q x → InTorus (gridPt q n x) := by
  intro n
  induction n with
  | zero => intro _ _ _ i; exact i.elim0
  | succ n ih =>
    intro x hx dx
    cases x with
    | nil => simp at hx
    | cons a x =>
      intro i
      match i with
      | ⟨0, _⟩ =>
        simp only [gridPt, List.getD_cons_zero]
        exact ⟨div_nonneg_nat a q hq, div_lt_one_nat a q hq (dx a (List.mem_cons_self ..))⟩
      | ⟨k + 1, hk⟩ =>
        have := ih x (by simpa using hx) (fun u hu => dx u (List.mem_cons_of_mem a hu)) ⟨k, by omega⟩
        simpa [gridPt] using this

/-! ## Section 3. Rounding a rational potential to an integer grid potential (H-disc) -/

/-- Integer grid potential: `h(v) = ⌊q² f(v/q)⌋` (as a natural number). -/
def discPot (q d : Nat) (f : Torus d → Rat) (v : List Nat) : Nat :=
  (Rat.floor ((q : Rat) * q * f (gridPt q d v))).toNat

/-- Integer potential bound: `⌊q² M⌋`. -/
def discBound (q : Nat) (M : Rat) : Nat := (Rat.floor ((q : Rat) * q * M)).toNat

/-- **THEOREM (`rational_potential_discretizes`, H-disc).** If `R ⊆ [0,1)^d` carries a bounded
    rational potential `f ≤ M` (`HasPotential d R M f`), then for every `q ≥ 1` and every list
    `S` of grid vectors `v ∈ [0,q)^d` with `v/q ∈ R`, the rounded potential
    `h(v) = ⌊q² f(v/q)⌋` is a discrete potential on `S` with slack `1` and bound `⌊q² M⌋`. -/
theorem rational_potential_discretizes {d q : Nat} {R : Torus d → Prop} {M : Rat}
    {f : Torus d → Rat} (hpot : HasPotential d R M f) (hq : 1 ≤ q) (S : List (List Nat))
    (hSg : ∀ x ∈ S, InGrid q d x) (hSR : ∀ x ∈ S, R (gridPt q d x)) :
    HasDiscretePotential q 1 (discBound q M) S (discPot q d f) := by
  have hq0 : (0 : Rat) < q := Rat.natCast_pos.2 (by omega)
  have hQ : (0 : Rat) ≤ (q : Rat) * q := Rat.mul_nonneg (Rat.le_of_lt hq0) (Rat.le_of_lt hq0)
  have hqne : (q : Rat) ≠ 0 := by grind
  refine ⟨?_, ?_⟩
  · intro x hx
    have hm := Rat.floor_monotone
      (Rat.mul_le_mul_of_nonneg_left (hpot.le_M _ (hSR x hx)) hQ)
    unfold discPot discBound; omega
  · intro x hx y hy z hz hmid
    have gx := hSg x hx; have gy := hSg y hy; have gz := hSg z hz
    have hc := cong_gridPt (by omega) d x y z gx.1 gy.1 gz.1 gx.2 gy.2 gz.2 hmid
    have hi := hpot.pot_ineq _ _ _ (hSR x hx) (hSR y hy) (hSR z hz) hc
    have hi' := Rat.mul_le_mul_of_nonneg_left hi hQ
    have hd := dsq_cast hqne d x z gx.1 gz.1
    have fy := Rat.floor_le ((q : Rat) * q * f (gridPt q d y))
    have fx := Rat.lt_floor_add_one ((q : Rat) * q * f (gridPt q d x))
    have fz := Rat.lt_floor_add_one ((q : Rat) * q * f (gridPt q d z))
    have n0 : ∀ v ∈ S, 0 ≤ Rat.floor ((q : Rat) * q * f (gridPt q d v)) := fun v hv =>
      Rat.le_floor_iff.2 (by
        have := Rat.mul_nonneg hQ (hpot.nonneg _ (hSR v hv)); simpa using this)
    have ny := n0 y hy; have nx := n0 x hx; have nz := n0 z hz
    unfold discPot
    generalize Rat.floor ((q : Rat) * q * f (gridPt q d y)) = Fy at fy ny
    generalize Rat.floor ((q : Rat) * q * f (gridPt q d x)) = Fx at fx nx
    generalize Rat.floor ((q : Rat) * q * f (gridPt q d z)) = Fz at fz nz
    have key : ((2 * Fy + ((dsq x z : Nat) : Int) : Int) : Rat) < ((Fx + Fz + 2 : Int) : Rat) := by
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast] at fx fz ⊢
      have e2 : ((2 : Int) : Rat) = 2 := rfl
      rw [e2, hd]
      grind
    have key' := Rat.intCast_lt_intCast.1 key
    omega

/-- **THEOREM (`rational_potential_block_family`).** Any `R ⊆ [0,1)^d` with a bounded rational
    potential, together with any lattice-point lower bound `L q ≤ #{v ∈ [0,q)^d : v/q ∈ R}`
    (witnessed by an explicit list for every prime `q`), satisfies
    `BlockPotentialFamily d L (q ↦ ⌊q² M⌋) 1`. -/
theorem rational_potential_block_family {d : Nat} {R : Torus d → Prop} {M : Rat}
    {f : Torus d → Rat} (hpot : HasPotential d R M f) (L : Nat → Nat)
    (hS : ∀ q : Nat, IsPrimeNat q → ∃ S : List (List Nat), S.Nodup ∧ (∀ x ∈ S, InGrid q d x) ∧
      (∀ x ∈ S, R (gridPt q d x)) ∧ L q ≤ S.length) :
    BlockPotentialFamily d L (fun q => discBound q M) 1 := by
  intro q hq
  obtain ⟨S, hnd, hg, hR, hL⟩ := hS q hq
  exact ⟨S, discPot q d f, hnd, hg,
    rational_potential_discretizes hpot (by have := hq.1; omega) S hg hR, hL⟩

/-- **THEOREM (`rational_potential_transfer`).** Unconditional composition with
    `block_transfer_conditional`: for prime `q > N`, `1 ≤ D`, `1 ≤ W`, `2W + k ≤ D²`,
    `N (2D-1)^{kd} < q^{kd}`, `N · (L q)^k ≤ (k ⌊q² M⌋ / W + 1) · (q^{kd} · r 3 N)`. -/
theorem rational_potential_transfer {d : Nat} {R : Torus d → Prop} {M : Rat}
    {f : Torus d → Rat} (hpot : HasPotential d R M f) (L : Nat → Nat)
    (hS : ∀ q : Nat, IsPrimeNat q → ∃ S : List (List Nat), S.Nodup ∧ (∀ x ∈ S, InGrid q d x) ∧
      (∀ x ∈ S, R (gridPt q d x)) ∧ L q ≤ S.length)
    {q k N D W : Nat} (hq : IsPrimeNat q) (hNq : N < q) (hD : 1 ≤ D) (hW : 1 ≤ W)
    (hWD : 2 * W + k ≤ D * D) (hbox : N * (2 * D - 1) ^ (k * d) < q ^ (k * d)) :
    N * (L q) ^ k ≤ (k * discBound q M / W + 1) * (q ^ (k * d) * r 3 N) :=
  block_transfer_conditional (rational_potential_block_family hpot L hS) hq hNq hD hW
    (by rw [Nat.mul_one]; exact hWD) hbox

/-! ## Section 4. The tower's base species `F_1` (dimension 1): explicit potential, explicit count -/

/-- Rational potential on `F_1 = {u ∈ [0,1) : ⟨u⟩ < 1/4}`: `f(u) = 2 ⟨u⟩²`. -/
def f1Pot : Torus 1 → Rat := fun x => 2 * (halfMod (x 0) * halfMod (x 0))

theorem normSq_one (x z : Torus 1) : normSq x z = (x 0 - z 0) * (x 0 - z 0) := by
  rw [normSq_eq_sum]
  simp [List.finRange_succ, List.finRange_zero]
  exact Rat.add_zero _

theorem par_rat (u v w : Rat) (e : u + w = 2 * v) :
    2 * (2 * (v * v)) + (u - w) * (u - w) ≤ 2 * (u * u) + 2 * (w * w) := by
  have hu : u = 2 * v - w := by grind
  rw [hu]
  have heq : 2 * (2 * (v * v)) + (2 * v - w - w) * (2 * v - w - w) =
      2 * ((2 * v - w) * (2 * v - w)) + 2 * (w * w) := by grind
  rw [heq]; exact Rat.le_refl

/-- **THEOREM (`f1_potential`).** `F_1` carries the bounded rational potential
    `f(u) = 2⟨u⟩²` with bound `M = 1/8` (`HasPotential 1 F1Set (1/8) f1Pot`). -/
theorem f1_potential : HasPotential 1 F1Set (1 / 8) f1Pot := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hr := TiltedReducibleTower.halfMod_range hx.1
    unfold f1Pot
    have := Rat.mul_nonneg hr.1 hr.1
    grind
  · intro x hx
    have hr := TiltedReducibleTower.halfMod_range hx.1
    have h2 := hx.2
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h2) hr.1
    unfold f1Pot
    grind
  · intro x y z hx hy hz hc
    have c0 := hc 0
    rw [normSq_one]
    unfold f1Pot
    obtain ⟨⟨x0, x1⟩, hxh⟩ := hx
    obtain ⟨⟨y0, y1⟩, hyh⟩ := hy
    obtain ⟨⟨z0, z1⟩, hzh⟩ := hz
    unfold Cong3AP1 at c0
    unfold halfMod at hxh hyh hzh ⊢
    generalize x 0 = a at *
    generalize y 0 = b at *
    generalize z 0 = c at *
    by_cases ha : a < 1 / 2 <;> by_cases hb : b < 1 / 2 <;> by_cases hc : c < 1 / 2 <;>
      simp only [ha, hb, hc, ite_true, ite_false] at hxh hyh hzh ⊢ <;>
      rcases c0 with e | e | e <;>
      first
        | (exfalso; grind)
        | (have := par_rat a b c (by grind); grind)
        | (have := par_rat a (b - 1 / 2) c (by grind); grind)
        | (have := par_rat (a - 1 / 2) b (c - 1 / 2) (by grind); grind)
        | (have := par_rat (a - 1 / 2) (b - 1 / 2) (c - 1 / 2) (by grind); grind)

/-- Explicit lattice points of `F_1` at resolution `q`: `[0, ⌊q/4⌋) ∪ [⌈q/2⌉, ⌈q/2⌉ + ⌊q/4⌋)`. -/
def f1Grid (q : Nat) : List (List Nat) :=
  (List.range (q / 4)).map (fun i => [i]) ++ (List.range (q / 4)).map (fun i => [(q + 1) / 2 + i])

theorem f1Grid_length (q : Nat) : (f1Grid q).length = 2 * (q / 4) := by
  simp [f1Grid]; omega

theorem f1Grid_mem {q : Nat} {v : List Nat} (hv : v ∈ f1Grid q) :
    ∃ a, v = [a] ∧ (4 * a < q ∨ (q ≤ 2 * a ∧ 4 * a < 3 * q)) := by
  simp only [f1Grid, List.mem_append, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨i, rfl, Or.inl (by omega)⟩
  · exact ⟨(q + 1) / 2 + i, rfl, Or.inr ⟨by omega, by omega⟩⟩

theorem f1Grid_nodup (q : Nat) : (f1Grid q).Nodup := by
  unfold f1Grid
  rw [List.nodup_append]
  refine ⟨nodup_map_of_inj _ _ (nodup_range' _) (fun a _ b _ h => by simpa using h),
    nodup_map_of_inj _ _ (nodup_range' _) (fun a _ b _ h => by simp at h; omega), ?_⟩
  intro u hu w hw heq
  simp only [List.mem_map, List.mem_range] at hu hw
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hw
  simp at heq; omega

theorem f1Grid_grid {q : Nat} : ∀ v ∈ f1Grid q, InGrid q 1 v := by
  intro v hv
  obtain ⟨a, rfl, ha⟩ := f1Grid_mem hv
  exact ⟨rfl, fun c hc => by simp at hc; omega⟩

theorem f1Grid_in_F1 {q : Nat} (hq : 1 ≤ q) : ∀ v ∈ f1Grid q, F1Set (gridPt q 1 v) := by
  intro v hv
  obtain ⟨a, rfl, ha⟩ := f1Grid_mem hv
  have h1 : (0 : Rat) < q := Rat.natCast_pos.2 (by omega)
  have haq : a < q := by omega
  have hgp : gridPt q 1 [a] 0 = (a : Rat) / q := by simp [gridPt]
  refine ⟨?_, ?_⟩
  · rw [hgp]; exact ⟨div_nonneg_nat a q (by omega), div_lt_one_nat a q (by omega) haq⟩
  · rw [hgp]
    unfold halfMod
    rcases ha with h | ⟨h, h'⟩
    · have h2 : ((4 * a : Nat) : Rat) < (q : Rat) := Rat.natCast_lt_natCast.2 h
      simp only [Rat.natCast_mul] at h2
      have hlt : (a : Rat) / q < 1 / 4 := by rw [Rat.div_lt_iff h1]; grind
      grind
    · have h2 : (q : Rat) ≤ ((2 * a : Nat) : Rat) := Rat.natCast_le_natCast.2 h
      have h3 : ((4 * a : Nat) : Rat) < ((3 * q : Nat) : Rat) := Rat.natCast_lt_natCast.2 h'
      simp only [Rat.natCast_mul] at h2 h3
      have hge : ¬ ((a : Rat) / q < 1 / 2) := by
        rw [Rat.div_lt_iff h1]; grind
      have hlt : (a : Rat) / q < 3 / 4 := by rw [Rat.div_lt_iff h1]; grind
      simp only [hge, ite_false]
      grind

/-- `⌊q² / 8⌋` computed in `ℕ`. -/
theorem discBound_one_eighth (q : Nat) : discBound q (1 / 8) = q * q / 8 := by
  unfold discBound
  have hlo : 8 * (q * q / 8) ≤ q * q := Nat.mul_div_le (q * q) 8
  have hhi : q * q < 8 * (q * q / 8 + 1) := by omega
  have hlo' : ((8 * (q * q / 8) : Nat) : Rat) ≤ ((q * q : Nat) : Rat) := Rat.natCast_le_natCast.2 hlo
  have hhi' : ((q * q : Nat) : Rat) < ((8 * (q * q / 8 + 1) : Nat) : Rat) :=
    Rat.natCast_lt_natCast.2 hhi
  simp only [Rat.natCast_mul, Rat.natCast_add] at hlo' hhi'
  have e1 : (((q * q / 8 : Nat) : Int) : Rat) ≤ (q : Rat) * q * (1 / 8) := by
    rw [Rat.intCast_natCast]; grind
  have e2 : (q : Rat) * q * (1 / 8) < (((q * q / 8 + 1 : Nat) : Int) : Rat) := by
    rw [Rat.intCast_natCast, Rat.natCast_add]; grind
  have f1 := Rat.le_floor_iff.2 e1
  have f2 := Rat.floor_lt_iff.2 e2
  omega

/-- **THEOREM (`f1_block_family`, H-count + H-disc for the base species `F_1`, unconditional).**
    `BlockPotentialFamily 1 (q ↦ 2⌊q/4⌋) (q ↦ ⌊q²/8⌋) 1`. The count `2⌊q/4⌋ ≥ q/2 - 2` is
    `q · vol(F_1) - O(1)` with `vol(F_1) = 1/2` and explicit error `≤ 2`. -/
theorem f1_block_family : BlockPotentialFamily 1 (fun q => 2 * (q / 4)) (fun q => q * q / 8) 1 := by
  have h := rational_potential_block_family f1_potential (fun q => 2 * (q / 4)) (fun q hq =>
    ⟨f1Grid q, f1Grid_nodup q, f1Grid_grid, f1Grid_in_F1 (by have := hq.1; omega),
      Nat.le_of_eq (f1Grid_length q).symm⟩)
  intro q hq
  obtain ⟨S, h', a, b, c, d⟩ := h q hq
  have c' : HasDiscretePotential q 1 (discBound q (1 / 8)) S h' := c
  rw [discBound_one_eighth] at c'
  exact ⟨S, h', a, b, c', d⟩

/-- **THEOREM (`f1_floor_transfer`, unconditional finite inequality).** For prime `q > N`,
    `1 ≤ D`, `1 ≤ W`, `2W + k ≤ D²`, `N (2D-1)^k < q^k`:
    `N · (2⌊q/4⌋)^k ≤ (k ⌊q²/8⌋ / W + 1) · (q^k · r 3 N)`. -/
theorem f1_floor_transfer {q k N D W : Nat} (hq : IsPrimeNat q) (hNq : N < q) (hD : 1 ≤ D)
    (hW : 1 ≤ W) (hWD : 2 * W + k ≤ D * D) (hbox : N * (2 * D - 1) ^ k < q ^ k) :
    N * (2 * (q / 4)) ^ k ≤ (k * (q * q / 8) / W + 1) * (q ^ k * r 3 N) := by
  have h := block_transfer_conditional f1_block_family hq hNq hD hW (by rw [Nat.mul_one]; exact hWD)
    (by rw [Nat.mul_one]; exact hbox)
  rw [Nat.mul_one] at h
  exact h

theorem prime_seven : IsPrimeNat 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all <;> omega

/-- **NonVacuity.** `f1_floor_transfer` at `q = 7, k = 1, N = 2, D = 2, W = 1`
    (hypotheses `2 < 7`, `2·1 + 1 ≤ 4`, `2·3 < 7` all hold): `2 · 2 ≤ 7 · (7 · r 3 2)`. -/
theorem f1_floor_transfer_nonvacuous :
    2 * (2 * (7 / 4)) ^ 1 ≤ (1 * (7 * 7 / 8) / 1 + 1) * (7 ^ 1 * r 3 2) :=
  f1_floor_transfer (q := 7) (k := 1) (N := 2) (D := 2) (W := 1) prime_seven (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **NonVacuity of `rational_potential_discretizes`.** The hypotheses are jointly satisfiable:
    `F_1` at `q = 8`, with the explicit list `f1Grid 8 = [[0],[1],[4],[5]]`. -/
theorem discretize_nonvacuous :
    HasDiscretePotential 8 1 (discBound 8 (1 / 8)) (f1Grid 8) (discPot 8 1 f1Pot) ∧
      (f1Grid 8).length = 4 :=
  ⟨rational_potential_discretizes f1_potential (by decide) (f1Grid 8) f1Grid_grid
    (f1Grid_in_F1 (by decide)), by decide⟩

/-! ## Section 5. A concrete unconditional instance: `7 ≤ r 3 100000` -/

/-- Trial division by every `m ∈ [2, s]`. -/
def noSmallDiv (q s : Nat) : Bool := (List.range' 2 (s - 1)).all (fun m => q % m != 0)

theorem isPrime_of_noSmallDiv {q s : Nat} (h2 : 2 ≤ q) (hs : q < (s + 1) * (s + 1))
    (hc : noSmallDiv q s = true) : IsPrimeNat q := by
  refine ⟨h2, fun d hd => Classical.byContradiction fun hne => ?_⟩
  obtain ⟨e, he⟩ := hd
  have hd0 : d ≠ 0 := by intro h0; subst h0; omega
  have he0 : e ≠ 0 := by intro h0; subst h0; omega
  have hd1 : d ≠ 1 := fun h => hne (Or.inl h)
  have he1 : e ≠ 1 := fun h => hne (Or.inr (by subst h; omega))
  have key : ∃ m, 2 ≤ m ∧ m ≤ s ∧ q % m = 0 := by
    by_cases hds : d ≤ s
    · exact ⟨d, by omega, hds, by rw [he]; exact Nat.mul_mod_right d e⟩
    · by_cases hes : e ≤ s
      · exact ⟨e, by omega, hes, by rw [he]; exact Nat.mul_mod_left d e⟩
      · have := Nat.mul_le_mul (show s + 1 ≤ d by omega) (show s + 1 ≤ e by omega)
        omega
  obtain ⟨m, hm2, hms, hm0⟩ := key
  have hall := List.all_eq_true.1 hc m (by rw [List.mem_range'_1]; omega)
  simp [hm0] at hall

set_option maxRecDepth 100000 in
theorem prime_100003 : IsPrimeNat 100003 :=
  isPrime_of_noSmallDiv (s := 316) (by decide) (by decide) (by decide)

/-- **THEOREM (`r3_100000_ge_7`, unconditional, kernel-checked).** `f1_floor_transfer` at
    `q = 100003`, `k = 5`, `N = 100000`, `D = 5000`, `W = 12499997` gives `7 ≤ r 3 100000`.
    This is far weaker than elementary bounds (e.g. greedy/Stanley-sequence constructions give
    thousands); it is a non-vacuity instance of the unconditional `F_1` chain, and says nothing
    about `C' < 2.15549`. -/
theorem r3_100000_ge_7 : 7 ≤ r 3 100000 := by
  have h := f1_floor_transfer (q := 100003) (k := 5) (N := 100000) (D := 5000) (W := 12499997)
    prime_100003 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h' : 100000 * (2 * (100003 / 4)) ^ 5 ≤
      (5 * (100003 * 100003 / 8) / 12499997 + 1) * 100003 ^ 5 * r 3 100000 := by
    rw [Nat.mul_assoc]; exact h
  simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reducePow, Nat.reduceAdd] at h'
  omega

end RationalPotentialDiscretization

#print axioms RationalPotentialDiscretization.dsq_cast
#print axioms RationalPotentialDiscretization.cong_gridPt
#print axioms RationalPotentialDiscretization.rational_potential_discretizes
#print axioms RationalPotentialDiscretization.rational_potential_block_family
#print axioms RationalPotentialDiscretization.rational_potential_transfer
#print axioms RationalPotentialDiscretization.f1_potential
#print axioms RationalPotentialDiscretization.f1_block_family
#print axioms RationalPotentialDiscretization.f1_floor_transfer
#print axioms RationalPotentialDiscretization.f1_floor_transfer_nonvacuous
#print axioms RationalPotentialDiscretization.discretize_nonvacuous
#print axioms RationalPotentialDiscretization.prime_100003
#print axioms RationalPotentialDiscretization.r3_100000_ge_7
