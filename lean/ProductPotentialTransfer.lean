-- SPDX-License-Identifier: Apache-2.0
import BehrendTransferHypotheses

/-!
# k-fold products of grid sets with discrete potentials

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Zero-Mathlib Lean 4.35.0. No proof placeholders, no `native_decide`, no new axioms.

The first step of the proof of Elsholtz–Roth (arXiv:2611.40206v1) Prop. 6.2 takes the
k-fold product `R^k ⊆ [0,1)^{kd}` of a `d`-dimensional set with potential `f`, using the
potential `f(x_1) + ... + f(x_k)`. This module proves the discrete form: if
`S ⊆ (ℤ/qℤ)^d` is duplicate-free and carries a discrete potential with slack `s` and
bound `K`, then `S^k ⊆ (ℤ/qℤ)^{kd}` is duplicate-free, has `|S|^k` elements, and carries
the summed potential with slack `k s` and bound `k K` (`product_potential`).

Consequence (`block_transfer_conditional`): the hypothesis `GridPotentialFamily` of
`BehrendTransferHypotheses` reduces to a hypothesis about one fixed block dimension `d`
(`BlockPotentialFamily d L K s`), which is the shape of the multi-species tower floors.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ProductPotentialTransfer

open Erdos142Patched BehrendDigitTransfer GreenWolfFiniteTransfer PotentialWindowTransfer
  BehrendTransferHypotheses

/-- `S^k` as concatenated vectors. -/
def prodPow (S : List (List Nat)) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => S.flatMap (fun x => (prodPow S k).map (fun w => x ++ w))

/-- Summed potential over `k` consecutive blocks of length `d`. -/
def potK (d : Nat) (h : List Nat → Nat) : Nat → List Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => fun v => h (v.take d) + potK d h k (v.drop d)

theorem modMid_append {q : Nat} : ∀ (x y z u v w : List Nat), x.length = y.length →
    x.length = z.length → ModMid q (x ++ u) (y ++ v) (z ++ w) → ModMid q x y z ∧ ModMid q u v w := by
  intro x
  induction x with
  | nil =>
    intro y z u v w hy hz hm
    cases y with
    | nil => cases z with
      | nil => exact ⟨True.intro, by simpa using hm⟩
      | cons _ _ => simp at hz
    | cons _ _ => simp at hy
  | cons a x ih =>
    intro y z u v w hy hz hm
    cases y with
    | nil => simp at hy
    | cons b y =>
      cases z with
      | nil => simp at hz
      | cons c z =>
        obtain ⟨h1, h2⟩ := hm
        obtain ⟨r1, r2⟩ := ih y z u v w (by simpa using hy) (by simpa using hz) h2
        exact ⟨⟨h1, r1⟩, r2⟩

theorem dsq_append : ∀ (x z u w : List Nat), x.length = z.length →
    dsq (x ++ u) (z ++ w) = dsq x z + dsq u w := by
  intro x
  induction x with
  | nil =>
    intro z u w hl
    cases z with
    | nil => simp [dsq]
    | cons _ _ => simp at hl
  | cons a x ih =>
    intro z u w hl
    cases z with
    | nil => simp at hl
    | cons c z =>
      simp only [List.cons_append, dsq]
      rw [ih z u w (by simpa using hl)]; omega

theorem mem_prodPow {S : List (List Nat)} {d : Nat} (_hlen : ∀ x ∈ S, x.length = d) :
    ∀ (k : Nat) (v : List Nat), v ∈ prodPow S (k + 1) →
      ∃ x ∈ S, ∃ w ∈ prodPow S k, v = x ++ w := by
  intro k v hv
  simp only [prodPow, List.mem_flatMap, List.mem_map] at hv
  obtain ⟨x, hx, w, hw, rfl⟩ := hv
  exact ⟨x, hx, w, hw, rfl⟩

theorem prodPow_grid {q d : Nat} {S : List (List Nat)} (hSg : ∀ x ∈ S, InGrid q d x) :
    ∀ (k : Nat) (v : List Nat), v ∈ prodPow S k → InGrid q (k * d) v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [prodPow, List.mem_singleton] at hv; subst hv
    exact ⟨by simp, fun c hc => by simp at hc⟩
  | succ k ih =>
    intro v hv
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_prodPow (fun x hx => (hSg x hx).1) k v hv
    have gx := hSg x hx; have gw := ih w hw
    refine ⟨by rw [List.length_append, gx.1, gw.1, Nat.succ_mul]; omega, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact gx.2 c h
    · exact gw.2 c h

theorem prodPow_length (S : List (List Nat)) : ∀ k : Nat, (prodPow S k).length = S.length ^ k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prodPow, List.length_flatMap, List.length_map, ih]
    rw [sum_map_const, Nat.pow_succ, Nat.mul_comm]

theorem nodup_flatMap_append {d : Nat} (M : List (List Nat)) (hM : M.Nodup) :
    ∀ (L : List (List Nat)), L.Nodup → (∀ x ∈ L, x.length = d) →
      (L.flatMap (fun x => M.map (fun w => x ++ w))).Nodup := by
  intro L
  induction L with
  | nil => intro _ _; exact List.nodup_nil
  | cons x t ih =>
    intro hL hlen
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_of_inj _ M hM (fun a _ b _ h => (List.append_inj h rfl).2),
      ih hL.2 (fun y hy => hlen y (List.mem_cons_of_mem x hy)), ?_⟩
    intro u hu v hv heq
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, hy, hv'⟩ := List.mem_flatMap.mp hv
    obtain ⟨w', _, rfl⟩ := List.mem_map.mp hv'
    have hxy := (List.append_inj heq (by rw [hlen x (List.mem_cons_self ..),
      hlen y (List.mem_cons_of_mem x hy)])).1
    subst hxy
    exact hL.1 hy

theorem prodPow_nodup {d : Nat} {S : List (List Nat)} (hS : S.Nodup) (hlen : ∀ x ∈ S, x.length = d) :
    ∀ k : Nat, (prodPow S k).Nodup := by
  intro k
  induction k with
  | zero => simp [prodPow]
  | succ k ih => exact nodup_flatMap_append (d := d) _ ih S hS hlen

/-- **THEOREM (`product_potential`).** If `S ⊆ (ℤ/qℤ)^d` is duplicate-free and carries a
    discrete potential `h` with slack `s` and bound `K`, then `S^k ⊆ (ℤ/qℤ)^{kd}` is
    duplicate-free, has `|S|^k` elements, and carries `potK d h k` with slack `k s` and
    bound `k K`. -/
theorem product_potential {q d s K : Nat} {S : List (List Nat)} {h : List Nat → Nat}
    (hS : S.Nodup) (hSg : ∀ x ∈ S, InGrid q d x) (hpot : HasDiscretePotential q s K S h) :
    ∀ k : Nat, (prodPow S k).Nodup ∧ (∀ v ∈ prodPow S k, InGrid q (k * d) v) ∧
      (prodPow S k).length = S.length ^ k ∧
      HasDiscretePotential q (k * s) (k * K) (prodPow S k) (potK d h k) := by
  intro k
  have hlen : ∀ x ∈ S, x.length = d := fun x hx => (hSg x hx).1
  refine ⟨prodPow_nodup hS hlen k, prodPow_grid hSg k, prodPow_length S k, ?_⟩
  induction k with
  | zero =>
    refine ⟨fun x _ => by simp [potK], ?_⟩
    intro x hx y hy z hz _
    simp only [prodPow, List.mem_singleton] at hx hy hz
    subst hx; subst hz
    simp [potK, dsq]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨x, hx, w, hw, rfl⟩ := mem_prodPow hlen k v hv
      simp only [potK]
      rw [List.take_left' (hlen x hx), List.drop_left' (hlen x hx)]
      have := hpot.1 x hx; have := ih.1 w hw
      rw [Nat.add_mul, Nat.one_mul]; omega
    · intro v hv v' hv' v'' hv'' hmid
      obtain ⟨x, hx, w, hw, rfl⟩ := mem_prodPow hlen k v hv
      obtain ⟨y, hy, w', hw', rfl⟩ := mem_prodPow hlen k v' hv'
      obtain ⟨z, hz, w'', hw'', rfl⟩ := mem_prodPow hlen k v'' hv''
      have lx := hlen x hx; have ly := hlen y hy; have lz := hlen z hz
      obtain ⟨m1, m2⟩ := modMid_append x y z w w' w'' (by rw [lx, ly]) (by rw [lx, lz]) hmid
      simp only [potK]
      rw [List.take_left' lx, List.drop_left' lx, List.take_left' ly, List.drop_left' ly,
        List.take_left' lz, List.drop_left' lz, dsq_append x z w w'' (by rw [lx, lz])]
      have e1 := hpot.2 x hx y hy z hz m1
      have e2 := ih.2 w hw w' hw' w'' hw'' m2
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- **Hypothesis shape (`BlockPotentialFamily d L K s`).** For every prime `q` there is a
    duplicate-free `S ⊆ (ℤ/qℤ)^d` with `L q ≤ |S|` carrying a discrete potential with
    slack `s` and bound `K q`. A definition, not an assumption. -/
def BlockPotentialFamily (d : Nat) (L K : Nat → Nat) (s : Nat) : Prop :=
  ∀ q : Nat, IsPrimeNat q → ∃ (S : List (List Nat)) (h : List Nat → Nat),
    S.Nodup ∧ (∀ x ∈ S, InGrid q d x) ∧ HasDiscretePotential q s (K q) S h ∧ L q ≤ S.length

theorem pow_le_pow_base {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

/-- **THEOREM (`block_transfer_conditional`).** CONDITIONAL on `BlockPotentialFamily d L K s`:
    for prime `q > N`, `1 ≤ D`, `1 ≤ W`, `2W + k s ≤ D²`, `N (2D-1)^{kd} < q^{kd}`,
    `N · (L q)^k ≤ (k K(q) / W + 1) · (q^{kd} · r 3 N)`. -/
theorem block_transfer_conditional {d s : Nat} {L K : Nat → Nat}
    (hH : BlockPotentialFamily d L K s) {q k N D W : Nat} (hq : IsPrimeNat q) (hNq : N < q)
    (hD : 1 ≤ D) (hW : 1 ≤ W) (hWD : 2 * W + k * s ≤ D * D)
    (hbox : N * (2 * D - 1) ^ (k * d) < q ^ (k * d)) :
    N * (L q) ^ k ≤ (k * K q / W + 1) * (q ^ (k * d) * r 3 N) := by
  obtain ⟨S, h, hS, hSg, hpot, hL⟩ := hH q hq
  obtain ⟨hnd, hg, hlen, hp⟩ := product_potential hS hSg hpot k
  have hT := potential_green_wolf_transfer hq hNq hD hW hWD hbox (prodPow S k) hnd hg
    (potK d h k) hp
  rw [hlen] at hT
  exact Nat.le_trans (Nat.mul_le_mul_left N (pow_le_pow_base hL k)) hT

/-- Non-vacuity: the one-dimensional Behrend digit block is a `BlockPotentialFamily`. -/
theorem behrend_block_family :
    BlockPotentialFamily 1 (fun q => (q + 1) / 2)
      (fun q => 2 * (1 * (((q + 1) / 2 - 1) * ((q + 1) / 2 - 1)))) 0 := by
  intro q hq
  obtain ⟨S, h, hS, hSg, hpot, hL⟩ := behrend_grid_family q 1 hq
  exact ⟨S, h, hS, hSg, hpot, by simpa using hL⟩

end ProductPotentialTransfer

#print axioms ProductPotentialTransfer.product_potential
#print axioms ProductPotentialTransfer.block_transfer_conditional
#print axioms ProductPotentialTransfer.behrend_block_family
