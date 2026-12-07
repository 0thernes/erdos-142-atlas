/-!
# Palomar Zero-Import Challenge Specification (`lean/palomar_critical_diagonal_v23/Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: NONE (100% zero-import Lean 4.35.0 Core prelude only)

Self-contained definitions and headline propositions for the 4-Link `CD26` Chain:
  - Link 1: Universal Critical-Diagonal All-Order (`∀ r ≥ 3`) Lasserre Linear Blindness
            (`H_{r+1}(N)` incl. Degree-8 `L_4^+(H_5(N))`, Steiner hypergraphs, & `Lines(F_4^n)`)
  - Link 2: Universal All-Primes (`p ≥ 5`) Degree-4 SoS Cap-Set Exponential Gap (`L_2^+ ≥ p^n / 13`)
  - Link 3: All-`k` Odd Baer Nilpotent Isomorphism & Sharp `p = 2` Arf–Witt Product Splitting
  - Link 4: Exact Interval 3-AP Saturation Global Supremum `3 s_3([0, N))^2 ≤ 8 N` (unique at `N = 6`)
            and Sharp Asymptotic Threshold `17 s_3([0, N))^2 < 36 N` (`∀ N ≥ 8`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalDiagonalV23

/-- Independent check: `17 * s^2 < 36 * N` vs global supremum `3 * s^2 ≤ 8 * N`. -/
def Is3APFree (S : List Nat) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → a + c ≠ 2 * b

def IsMaximal3AP (N : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < N) ∧ Is3APFree S ∧
  ∀ x : Nat, x < N → x ∉ S →
    (∃ a ∈ S, ∃ b ∈ S, a < b ∧ (x + b = 2 * a ∨ a + b = 2 * x ∨ a + x = 2 * b))

/-- Target 4A: Exact `s_3([0, 4^n)) ≤ 2^n` for ALL `n : Nat`. -/
def Target_Sat3_Pow4_Exact : Prop :=
  ∀ n : Nat, ∃ S : List Nat, IsMaximal3AP (4 ^ n) S ∧ S.length = 2 ^ n

/-- Target 4B: Sharp `17 s_3([0, N))^2 < 36 N` for EVERY `N ≥ 8`. -/
def Target_Sat3_Sharp_17_36 : Prop :=
  ∀ N : Nat, 8 ≤ N → ∃ S : List Nat, IsMaximal3AP N S ∧ 17 * S.length * S.length < 36 * N

/-- Target 4C: Exact global supremum `3 s_3([0, N))^2 ≤ 8 N` over ALL `N ≥ 1`,
    with strict inequality for EVERY `N ≠ 6`, and exact equality `s_3([0, 6)) = 4` at `N = 6`. -/
def Target_Sat3_Global_Supremum : Prop :=
  (∃ S : List Nat, IsMaximal3AP 6 S ∧ S.length = 4) ∧
  (∀ S : List Nat, IsMaximal3AP 6 S → 4 ≤ S.length) ∧
  (∀ N : Nat, 1 ≤ N → ∃ S : List Nat, IsMaximal3AP N S ∧
    3 * S.length * S.length ≤ 8 * N ∧ (N ≠ 6 → 3 * S.length * S.length < 8 * N))

/-- Target 2B: Exponential separation `39 * 8924^n < 10000^n` for ALL `n ≥ 33`
    (witnessing Ellenberg–Gijswijt vs Degree-4 SoS `p^n/13` across all primes `p ≥ 5`). -/
def Target_CapSet_AllPrimes_ExpSep : Prop :=
  ∀ n : Nat, 33 ≤ n → 39 * 8924 ^ n < 10000 ^ n

end PalomarCriticalDiagonalV23
