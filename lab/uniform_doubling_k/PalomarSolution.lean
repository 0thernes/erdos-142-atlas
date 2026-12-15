-- SPDX-License-Identifier: Apache-2.0
import UniformDoublingK.Core
import UniformDoublingK.DualCerts

/-!
# Palomar Solution Surface for `erdos-142-uniform-doubling-k`

Discharges all six theorems of `PalomarChallenge.lean` under identical fully-qualified
names (`UniformDoublingK.Palomar.*`) without importing `PalomarChallenge.lean`.
Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms
(audits strictly within `[propext, Classical.choice, Quot.sound]`).
-/

namespace UniformDoublingK.Palomar

open UniformDoublingK.Core
open UniformDoublingK.DualCerts

theorem all_k_cantor_doubling (k d m N : Nat)
    (hk : 4 ≤ k) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ d)
    (hpack : 2 * m * (k - 1) ^ d ≤ (k - 3) * (k - 2) ^ d)
    (hN : 1 ≤ N) :
    (2 * m + 1) * r k N ≤ (m + 1) * r k (2 * N) :=
  all_k_cantor_doubling_proof k d m N hk hm1 hm2 hpack hN

theorem all_k_general_multiplier_cantor (M k d m N : Nat)
    (hM : 2 ≤ M) (hk : M + 2 ≤ k) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ d)
    (hpack : M * m * (k - 1) ^ d ≤ (k - 1 - M) * (k - 2) ^ d)
    (hN : 1 ≤ N) :
    (m * M + 1) * r k N ≤ (m + 1) * r k (M * N) :=
  all_k_general_multiplier_cantor_proof M k d m N hM hk hm1 hm2 hpack hN

theorem universal_ceiling_all_M (M k : Nat) (hM : 2 ≤ M) (hk : M + 1 ≤ k) :
    let N0 := (k + M - 1) / M
    1 ≤ N0 ∧ N0 * r k (M * N0) ≤ (M * N0 - 1) * r k N0 :=
  universal_ceiling_all_M_proof M k hM hk

theorem all_k_exact_first_order_rate (k N : Nat) (hk : 10 ≤ k) (hN : 1 ≤ N) :
    let d := bitLen k
    let m := ((k - 3) * (k - 1 - d)) / (2 * (k - 1))
    1 ≤ m ∧ (2 * m + 1) * r k N ≤ (m + 1) * r k (2 * N) :=
  all_k_exact_first_order_rate_proof k N hk hN

theorem inf_doubling_tends_to_two (q : Nat) (hq : 1 ≤ q) :
    ∃ K0 : Nat, ∀ k : Nat, K0 ≤ k → ∀ N : Nat, 1 ≤ N →
      (2 * q - 1) * r k N ≤ q * r k (2 * N) :=
  inf_doubling_tends_to_two_proof q hq

theorem small_k_sharp_all_N_bounds :
    (∀ k N : Nat, 6 ≤ k → 1 ≤ N → 17 * r k N ≤ 11 * r k (2 * N)) ∧
    (∀ k N : Nat, 7 ≤ k → 1 ≤ N → 21 * r k N ≤ 13 * r k (2 * N)) ∧
    (∀ k N : Nat, 8 ≤ k → 1 ≤ N → 5 * r k N ≤ 3 * r k (2 * N)) ∧
    (∀ k N : Nat, 9 ≤ k → 1 ≤ N → 32 * r k N ≤ 19 * r k (2 * N)) ∧
    (∀ k N : Nat, 10 ≤ k → 1 ≤ N → 19 * r k N ≤ 11 * r k (2 * N)) ∧
    (∀ k N : Nat, 12 ≤ k → 1 ≤ N → 16 * r k N ≤ 9 * r k (2 * N)) ∧
    (∀ k N : Nat, 16 ≤ k → 1 ≤ N → 11 * r k N ≤ 6 * r k (2 * N)) :=
  ⟨k6_all_N_17_over_11, k7_all_N_21_over_13, k8_all_N_5_over_3,
   k9_all_N_32_over_19, k10_all_N_19_over_11, k12_all_N_16_over_9, k16_all_N_11_over_6⟩

end UniformDoublingK.Palomar
