/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.

FORMAL RED-TEAM REFUTATION OF `lean/Erdos142Patched.lean` (GLM P10 Patch, commit 0bdf2c9):
Zero-Mathlib, zero-Classical.choice Lean 4.35.0 proof that `Nat.log2` truncation inside
`Formula.pow` is NOT harmless for `RelOne`:
  `g(N) = 2 ^ Nat.log2 N` fails `RelOne (fun N => N) g` because at every `N = 2^(k+1) - 1`,
  `g(N) = 2^k` so `2 * g(N) = N + 1` (a persistent factor-of-2 sawtooth violating `RelOne` at `m = 4`!).
-/

namespace Neon4Erdos142

/-- Verbatim `RelOne` relation from `lean/Erdos142Patched.lean` (lines 65-67). -/
def PatchedRelOne (f g : Nat → Nat) : Prop :=
  ∀ m : Nat, 2 ≤ m → ∃ N₀ : Nat, ∀ N ≥ N₀,
    (m - 1) * g N ≤ m * f N ∧ m * f N ≤ (m + 1) * g N

/-- For every `k : Nat`, `Nat.log2 (2 ^ (k + 1) - 1) = k`, so `2 ^ Nat.log2 (2 ^ (k + 1) - 1) = 2 ^ k`. -/
theorem log2_two_pow_succ_sub_one (k : Nat) :
    Nat.log2 (2 ^ (k + 1) - 1) = k := by
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  have hge : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  have hlt : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := by omega
  have hlo : k ≤ Nat.log2 (2 ^ (k + 1) - 1) := (Nat.le_log2 (by omega)).mpr hge
  have hhi : Nat.log2 (2 ^ (k + 1) - 1) < k + 1 := (Nat.log2_lt (by omega)).mpr hlt
  omega

/-- Auxiliary exponential dominance: `N₀ ≤ 2 ^ (N₀ + 1) - 1` for every `N₀ : Nat`. -/
theorem le_two_pow_succ_sub_one (n : Nat) : n ≤ 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
    rw [Nat.pow_succ]
    omega

/-- **Formal Refutation of `lean/Erdos142Patched.lean` Line 101 ("truncation is harmless"):**
    `2 ^ Nat.log2 N` is NOT `PatchedRelOne`-equivalent to `N` (factor-of-2 sawtooth at `2^(k+1) - 1`).
    Zero Mathlib, ZERO `Classical.choice`! -/
theorem nat_log2_truncation_not_harmless_for_relOne :
    ¬ PatchedRelOne (fun N => N) (fun N => 2 ^ Nat.log2 N) := by
  intro hrel
  obtain ⟨N₀, hN⟩ := hrel 4 (by decide)
  let k := N₀ + 2
  let N := 2 ^ (k + 1) - 1
  have hN_ge : N ≥ N₀ := by
    have hle := le_two_pow_succ_sub_one k
    omega
  have h4 := (hN N hN_ge).2
  dsimp only at h4
  have hlog : Nat.log2 N = k := log2_two_pow_succ_sub_one k
  rw [hlog] at h4
  -- Now `4 * (2^(k+1) - 1) ≤ 5 * 2^k`, i.e., `8 * 2^k - 4 ≤ 5 * 2^k`, i.e., `3 * 2^k ≤ 4` — FALSE for k ≥ 2!
  have hpow_ge : 4 ≤ 2 ^ k := by
    have h2 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ k)
    exact h2
  have hN_def : N = 2 ^ k * 2 - 1 := by
    show 2 ^ (k + 1) - 1 = 2 ^ k * 2 - 1
    rw [Nat.pow_succ]
  rw [hN_def] at h4
  omega

end Neon4Erdos142
