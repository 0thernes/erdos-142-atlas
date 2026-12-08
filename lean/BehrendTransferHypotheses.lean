-- SPDX-License-Identifier: Apache-2.0
import PotentialWindowTransfer

/-!
# The tower → `r_3(N)` transfer: proved chain, stated hypotheses, and a conditional theorem

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Zero-Mathlib Lean 4.35.0. No proof placeholders, no `native_decide`, no new axioms.
Everything in this file is kernel-checked. The hypothesis below is a `Prop` *definition*
that appears only as an explicit premise; it is never asserted.

## What is proved (kernel-checked, standard axioms only)
* `BehrendDigitTransfer.behrend_explicit_N`: `(2m-1)^n ≤ N →
  m^n ≤ (n(m-1)² + 1) · r 3 N` (Behrend 1946, exact finite form).
* `GreenWolfFiniteTransfer.green_wolf_finite_transfer_explicit`: wrap-around transfer
  from `D`-robust 3-AP-free sets in `(ℤ/qℤ)^n`, `q` prime, `N < q`,
  `N(2D-1)^n < q^n`, to `N·|S| ≤ q^n · r 3 N`.
* `PotentialWindowTransfer.potential_green_wolf_transfer`: a discrete potential with
  slack `s` and bound `K` gives `N·|S| ≤ (K/W+1)·(q^n · r 3 N)` when `2W + s ≤ D²`.
* `tower_transfer_conditional` (below): any family satisfying `GridPotentialFamily L K s`
  gives `N · L q n ≤ (K q n / W + 1) · (q^n · r 3 N)`.
* `behrend_grid_family` (below): the Behrend sphere family satisfies
  `GridPotentialFamily` unconditionally, so the whole Green–Wolf chain is non-vacuous
  (`behrend_green_wolf_route`).

## What is NOT proved (open hypotheses, stated, not assumed anywhere as axioms)
* **(H-count/H-disc)** that the multi-species tower floors `msTowerB/G/F n` with their
  rational potentials (`multispecies_potential_step`) yield grid families satisfying
  `GridPotentialFamily L K s` with `L q n ≥ q^n · ρ^{n - o(n)}`, `ρ = 0.559472`, and
  `K q n = O(n q²)`. This needs a lattice-point count of the floors (volume) and a
  rounding of the rational potentials to integers. It is not formalized.
* **(H-spec)** that the spectral enclosure certified in `MultiSpeciesReducibleTower`
  gives `vol(T_d)^{1/d} → r_∞ ≥ 0.559472`. Not formalized.
* **(H-asymp)** the choice `n ≈ √(2 ln N / ln(1/ρ))` turning the finite inequality into
  `r_3(N) ≥ N · exp(-(C' + o(1)) √(ln N))` with `C' = 2√(ln ρ^{-2})`. Not formalized.
* `MultiSpeciesReducibleTower.multispecies_behrend_nat_lt_2_15549` is constant arithmetic
  only: `(10^6/559472)^2 < expTaylor(1.161525, 14)` and `4·1.161525 < 2.15549²`. It says
  `2√(ln r^{-2}) < 2.15549` for `r = 0.559472`. It is not, by itself, a lower bound for
  `r_3(N)`. It is deliberately not imported here: `MultiSpeciesReducibleTower` is not in
  the CI `defaultTargets`, and this module must stay in the CI build.

References: F. A. Behrend, PNAS 32 (1946) 331–332; C. Elsholtz, Z. Hunter, L. Proske,
L. Sauermann, arXiv:2406.12290 (2024); C. Elsholtz and A. Roth, arXiv:2611.40206v1 (2026),
Prop. 6.2 and Thm. 1.2. See `BEHREND_TRANSFER_STATEMENT_FIDELITY.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BehrendTransferHypotheses

open Erdos142Patched BehrendDigitTransfer GreenWolfFiniteTransfer PotentialWindowTransfer

/-- **Hypothesis shape (`GridPotentialFamily L K s`).** For every prime `q` and every `n`
    there is a duplicate-free `S ⊆ (ℤ/qℤ)^n` with `L q n ≤ |S|` carrying a discrete
    potential with slack `s` bounded by `K q n`. This is a definition; the multi-species
    instance is the open hypothesis (H-count/H-disc). -/
def GridPotentialFamily (L K : Nat → Nat → Nat) (s : Nat) : Prop :=
  ∀ q n : Nat, IsPrimeNat q → ∃ (S : List (List Nat)) (h : List Nat → Nat),
    S.Nodup ∧ (∀ x ∈ S, InGrid q n x) ∧ HasDiscretePotential q s (K q n) S h ∧ L q n ≤ S.length

/-- **THEOREM (`tower_transfer_conditional`).** CONDITIONAL on `GridPotentialFamily L K s`:
    for prime `q > N`, `1 ≤ D`, `1 ≤ W`, `2W + s ≤ D²`, `N(2D-1)^n < q^n`,
    `N · L q n ≤ (K q n / W + 1) · (q^n · r 3 N)`. -/
theorem tower_transfer_conditional {L K : Nat → Nat → Nat} {s : Nat}
    (hH : GridPotentialFamily L K s) {q n N D W : Nat} (hq : IsPrimeNat q) (hNq : N < q)
    (hD : 1 ≤ D) (hW : 1 ≤ W) (hWD : 2 * W + s ≤ D * D) (hbox : N * (2 * D - 1) ^ n < q ^ n) :
    N * L q n ≤ (K q n / W + 1) * (q ^ n * r 3 N) := by
  obtain ⟨S, h, hS, hSg, hpot, hL⟩ := hH q n hq
  exact Nat.le_trans (Nat.mul_le_mul_left N hL)
    (potential_green_wolf_transfer hq hNq hD hW hWD hbox S hS hSg h hpot)

/-! ## Non-vacuity: the Behrend sphere family satisfies the hypothesis shape -/

theorem par_coord {a b c : Nat} (h : a + c = 2 * b) :
    2 * (2 * (b * b)) + ((a - c) * (a - c) + (c - a) * (c - a)) ≤ 2 * (a * a) + 2 * (c * c) := by
  rcases Nat.le_total a c with hac | hca
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hac
    have e1 : a - (a + t) = 0 := by omega
    have e2 : a + t - a = t := by omega
    rw [e1, e2]
    have hb : (2 * b) * (2 * b) = (2 * a + t) * (2 * a + t) := by rw [show 2 * b = 2 * a + t by omega]
    grind
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hca
    have e1 : c - (c + t) = 0 := by omega
    have e2 : c + t - c = t := by omega
    rw [e1, e2]
    have hb : (2 * b) * (2 * b) = (2 * c + t) * (2 * c + t) := by rw [show 2 * b = 2 * c + t by omega]
    grind

/-- Parallelogram law on small digits: no wrap-around when `2m - 1 ≤ q`. -/
theorem par_vec {q m : Nat} (hmq : 2 * m ≤ q + 1) : ∀ (y x z : List Nat),
    DigitsLt m x → DigitsLt m y → DigitsLt m z → ModMid q x y z →
    2 * (2 * sumSq y) + dsq x z ≤ 2 * sumSq x + 2 * sumSq z := by
  intro y
  induction y with
  | nil =>
    intro x z _ _ _ hmid
    cases x with
    | nil => cases z with
      | nil => simp [sumSq, dsq]
      | cons _ _ => exact absurd hmid (by simp [ModMid, Coord3])
    | cons _ _ => cases z <;> exact absurd hmid (by simp [ModMid, Coord3])
  | cons b y ih =>
    intro x z dx dy dz hmid
    cases x with
    | nil => cases z <;> exact absurd hmid (by simp [ModMid, Coord3])
    | cons a x =>
      cases z with
      | nil => exact absurd hmid (by simp [ModMid, Coord3])
      | cons c z =>
        obtain ⟨h1, h2⟩ := hmid
        have ha := dx a (List.mem_cons_self ..); have hb := dy b (List.mem_cons_self ..)
        have hc := dz c (List.mem_cons_self ..)
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        have hc0 := par_coord h1
        have hr := ih x z (fun u hu => dx u (List.mem_cons_of_mem a hu))
          (fun u hu => dy u (List.mem_cons_of_mem b hu)) (fun u hu => dz u (List.mem_cons_of_mem c hu)) h2
        simp only [sumSq, dsq]
        grind

/-- **THEOREM (`behrend_grid_family`).** With `m = (q+1)/2`, the full digit box `[0,m)^n`
    with potential `2·Σ x_i²` is a `GridPotentialFamily` with `L q n = m^n`,
    `K q n = 2·n·(m-1)²`, slack `0`. Unconditional. -/
theorem behrend_grid_family :
    GridPotentialFamily (fun q n => ((q + 1) / 2) ^ n)
      (fun q n => 2 * (n * (((q + 1) / 2 - 1) * ((q + 1) / 2 - 1)))) 0 := by
  intro q n hq
  have hq2 := hq.1
  refine ⟨allVecs ((q + 1) / 2) n, fun x => 2 * sumSq x, nodup_allVecs _ n, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨hl, hd⟩ := mem_allVecs n x hx
    exact ⟨hl, fun c hc => by have := hd c hc; omega⟩
  · intro x hx
    obtain ⟨hl, hd⟩ := mem_allVecs n x hx
    have := sumSq_le x hd
    rw [hl] at this
    show 2 * sumSq x ≤ 2 * (n * (((q + 1) / 2 - 1) * ((q + 1) / 2 - 1)))
    omega
  · intro x hx y hy z hz hmid
    have := par_vec (q := q) (m := (q + 1) / 2) (by omega) y x z (mem_allVecs n x hx).2
      (mem_allVecs n y hy).2 (mem_allVecs n z hz).2 hmid
    omega
  · exact Nat.le_of_eq (length_allVecs _ n).symm

/-- **THEOREM (`behrend_green_wolf_route`).** Unconditional instance of the conditional
    chain: for prime `q > N`, `1 ≤ D`, `1 ≤ W`, `2W ≤ D²`, `N(2D-1)^n < q^n`, with
    `m = (q+1)/2`: `N · m^n ≤ (2n(m-1)²/W + 1) · (q^n · r 3 N)`. -/
theorem behrend_green_wolf_route {q n N D W : Nat} (hq : IsPrimeNat q) (hNq : N < q)
    (hD : 1 ≤ D) (hW : 1 ≤ W) (hWD : 2 * W ≤ D * D) (hbox : N * (2 * D - 1) ^ n < q ^ n) :
    N * ((q + 1) / 2) ^ n ≤
      (2 * (n * (((q + 1) / 2 - 1) * ((q + 1) / 2 - 1))) / W + 1) * (q ^ n * r 3 N) :=
  tower_transfer_conditional behrend_grid_family hq hNq hD hW (by omega) hbox

end BehrendTransferHypotheses
