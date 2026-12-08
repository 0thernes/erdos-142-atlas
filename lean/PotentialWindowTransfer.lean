-- SPDX-License-Identifier: Apache-2.0
import GreenWolfFiniteTransfer

/-!
# Potential windows: from a discrete potential to a robust set, then to `r_3(N)`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Zero-Mathlib Lean 4.35.0. No proof placeholders, no `native_decide`, no new axioms.

This is the discrete form of the first paragraph of the proof of Elsholtz–Roth
(arXiv:2611.40206v1) Prop. 6.2: a set carrying a potential `f` with
`2 f(y) + ‖x - z‖² ≤ f(x) + f(z)` along mod-1 3-APs is cut into level windows of width
`δ²/2`; inside one window every mod-1 3-AP has `‖x - z‖ < δ`, i.e. the window is
robustly 3-AP-free. Here the torus `[0,1)^n` is the grid `(ℤ/qℤ)^n`, the potential is
an integer `h` on grid points (think `h ≈ q² f(v/q)`), `‖·‖²` is the integer squared
distance `dsq` of the representatives in `[0,q)`, and a slack `s` absorbs rounding.

Main results
* `dsq_small_diff`: `dsq x z < D²` implies `SmallDiff q D x z`.
* `potential_window_robust`: some window of width `W` (with `2W + s ≤ D²`) holds at least
  `|S| / (K/W + 1)` points and is `D`-robustly 3-AP-free modulo `q`.
* `potential_green_wolf_transfer`: combined with `green_wolf_finite_transfer_explicit`,
  `N * |S| ≤ (K/W + 1) * (q^n * r 3 N)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PotentialWindowTransfer

open Erdos142Patched BehrendDigitTransfer GreenWolfFiniteTransfer

/-- Integer squared Euclidean distance of representatives in `[0, q)`. -/
def dsq : List Nat → List Nat → Nat
  | a :: x, c :: z => ((a - c) * (a - c) + (c - a) * (c - a)) + dsq x z
  | _, _ => 0

/-- A discrete potential with slack `s` and bound `K` on `S`. -/
def HasDiscretePotential (q s K : Nat) (S : List (List Nat)) (h : List Nat → Nat) : Prop :=
  (∀ x ∈ S, h x ≤ K) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ModMid q x y z → 2 * h y + dsq x z ≤ h x + h z + s

theorem coord_small {q D a c : Nat} (_hD : 1 ≤ D) (ha : a < q) (hc : c < q)
    (hsq : (a - c) * (a - c) + (c - a) * (c - a) < D * D) :
    inBox1 q D ((c + q - a) % q) = true := by
  have hac : a - c < D := by
    apply Classical.byContradiction; intro hn
    have := Nat.mul_le_mul (Nat.le_of_not_lt hn) (Nat.le_of_not_lt hn); omega
  have hca : c - a < D := by
    apply Classical.byContradiction; intro hn
    have := Nat.mul_le_mul (Nat.le_of_not_lt hn) (Nat.le_of_not_lt hn); omega
  simp only [inBox1, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hle : a ≤ c
  · left
    have : c + q - a = (c - a) + q := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · right
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem dsq_small_diff {q D : Nat} (hD : 1 ≤ D) : ∀ (x z : List Nat), x.length = z.length →
    DigitsLt q x → DigitsLt q z → dsq x z < D * D → SmallDiff q D x z := by
  intro x
  induction x with
  | nil => intro z hl _ _ _; cases z with | nil => exact True.intro | cons _ _ => simp at hl
  | cons a x ih =>
    intro z hl dx dz hs
    cases z with
    | nil => simp at hl
    | cons c z =>
      simp only [dsq] at hs
      exact ⟨coord_small hD (dx a (List.mem_cons_self ..)) (dz c (List.mem_cons_self ..)) (by omega),
        ih z (by simpa using hl) (fun u hu => dx u (List.mem_cons_of_mem a hu))
          (fun u hu => dz u (List.mem_cons_of_mem c hu)) (by omega)⟩

theorem window_bounds (W v : Nat) (hW : 1 ≤ W) : W * (v / W) ≤ v ∧ v < W * (v / W) + W := by
  have h1 := Nat.div_add_mod v W
  have h2 := Nat.mod_lt v (show 0 < W by omega)
  omega

/-- **THEOREM (`potential_window_robust`).** Some potential window of width `W` contains at
    least `|S|/(K/W+1)` points and is `D`-robustly 3-AP-free modulo `q`. -/
theorem potential_window_robust {q n D W s K : Nat} (hD : 1 ≤ D) (hW : 1 ≤ W)
    (hWD : 2 * W + s ≤ D * D) (S : List (List Nat)) (hSg : ∀ x ∈ S, InGrid q n x)
    (h : List Nat → Nat) (hpot : HasDiscretePotential q s K S h) :
    ∃ j, j ≤ K / W ∧
      S.length ≤ (K / W + 1) * (S.filter (fun x => h x / W == j)).length ∧
      RobustFree q D (S.filter (fun x => h x / W == j)) := by
  obtain ⟨j, hj, hlen⟩ := exists_large_level (fun x => h x / W) (K / W) S
    (fun x hx => Nat.div_le_div_right (hpot.1 x hx))
  refine ⟨j, hj, hlen, ?_⟩
  intro x hx y hy z hz hmid
  have hx' := List.mem_filter.mp hx; have hy' := List.mem_filter.mp hy; have hz' := List.mem_filter.mp hz
  simp only [beq_iff_eq] at hx' hy' hz'
  have hp := hpot.2 x hx'.1 y hy'.1 z hz'.1 hmid
  have bx := window_bounds W (h x) hW; have by' := window_bounds W (h y) hW
  have bz := window_bounds W (h z) hW
  rw [hx'.2] at bx; rw [hy'.2] at by'; rw [hz'.2] at bz
  have hsmall : dsq x z < D * D := by omega
  exact dsq_small_diff hD x z (by rw [(hSg x hx'.1).1, (hSg z hz'.1).1]) (hSg x hx'.1).2
    (hSg z hz'.1).2 hsmall

/-- **THEOREM (`potential_green_wolf_transfer`).** Let `q` be prime, `N < q`, `1 ≤ D`,
    `1 ≤ W`, `2W + s ≤ D²`, and `N * (2D-1)^n < q^n`. If a duplicate-free `S ⊆ (ℤ/qℤ)^n`
    carries a discrete potential with slack `s` bounded by `K`, then
    `N * |S| ≤ (K/W + 1) * (q^n * r 3 N)`. -/
theorem potential_green_wolf_transfer {q n N D W s K : Nat} (hq : IsPrimeNat q) (hNq : N < q)
    (hD : 1 ≤ D) (hW : 1 ≤ W) (hWD : 2 * W + s ≤ D * D) (hbox : N * (2 * D - 1) ^ n < q ^ n)
    (S : List (List Nat)) (hS : S.Nodup) (hSg : ∀ x ∈ S, InGrid q n x)
    (h : List Nat → Nat) (hpot : HasDiscretePotential q s K S h) :
    N * S.length ≤ (K / W + 1) * (q ^ n * r 3 N) := by
  obtain ⟨j, _, hlen, hrob⟩ := potential_window_robust hD hW hWD S hSg h hpot
  have hT := green_wolf_finite_transfer_explicit hq hNq hD (S.filter (fun x => h x / W == j))
    (nodup_filter _ hS) (fun x hx => hSg x (List.mem_filter.mp hx).1) hrob hbox
  calc N * S.length ≤ N * ((K / W + 1) * (S.filter (fun x => h x / W == j)).length) :=
        Nat.mul_le_mul_left N hlen
    _ = (K / W + 1) * (N * (S.filter (fun x => h x / W == j)).length) := by
        rw [← Nat.mul_assoc, Nat.mul_comm N, Nat.mul_assoc]
    _ ≤ (K / W + 1) * (q ^ n * r 3 N) := Nat.mul_le_mul_left _ hT

end PotentialWindowTransfer

#print axioms PotentialWindowTransfer.dsq_small_diff
#print axioms PotentialWindowTransfer.potential_window_robust
#print axioms PotentialWindowTransfer.potential_green_wolf_transfer
