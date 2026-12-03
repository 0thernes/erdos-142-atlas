import ErdosSelfridgeKAP
import MakerBreaker4AP_MF
import MakerBreaker4AP_BF16
import MakerBreaker4AP_BF17

/-!
# General `k`-AP Erdős-Selfridge Potential Theorem & Complete 4-AP Maker-Breaker Classification (`P5.22` / `Q14`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard-axiom-only Lean 4.35.0
master theorem unifying:

1. **General `k`-AP Erdős-Selfridge Potential Theorem (`ErdosSelfridgeKAP.erdos_selfridge_breaker_wins`)**:
   Proved for ALL `k ≥ 2`, ALL `N : Nat`, and ALL disjoint board states `(M, B)` with axioms
   `[propext, Quot.sound]` only (zero `Classical.choice`).
2. **Complete 4-AP Maker-Breaker Classification for ALL `N : Nat`**:
   - `makerFirst_4AP_iff`: `MakerWins 4 N true 0 0 ↔ 13 ≤ N`
   - `breakerWins_4AP_mf_iff`: `BreakerWins 4 N true 0 0 ↔ N ≤ 12`
   - `breakerFirst_4AP_iff`: `MakerWins 4 N false 0 0 ↔ 17 ≤ N`
   - `breakerWins_4AP_bf_iff`: `BreakerWins 4 N false 0 0 ↔ N ≤ 16`
   All four boundary games (`N = 12, 13, 16, 17`) are certified via `O(log V)` balanced-Trie
   topological strategy DAGs (`316`, `160`, `7948`, `3844` canonical nodes) verified by pure
   kernel `by decide` with reflection symmetry, double-threat forks, and 0/1-ply Erdős-Selfridge leaves.
3. **Unconditional 5-AP & 6-AP Erdős-Selfridge Breaker Bounds (`Q14`)**:
   - `breakerWins_5_mf_le_10`: `∀ N ≤ 10, BreakerWins 5 N true 0 0` (`8 < 16 = 2^4`)
   - `breakerWins_5_bf_le_12`: `∀ N ≤ 12, BreakerWins 5 N false 0 0` (`12 < 32 = 2^5`)
   - `breakerWins_6_14_mf`: `BreakerWins 6 14 true 0 0` (`13 < 32 = 2^5`)
   - `breakerWins_6_18_bf`: `BreakerWins 6 18 false 0 0` (`24 < 64 = 2^6`)
   (In `lab/affine_folner_suite/mb_k5_omp.cpp`, our multi-threaded bitboard solver further pinpoints
   the exact `k = 5` Maker-First threshold at `N = 28` and tightens Breaker-First to `31 ≤ M_BF(5) ≤ 36`.)
-/

set_option autoImplicit false

open ErdosSelfridgeKAP
open MakerBreaker4AP

namespace MakerBreakerKAPMaster

/-- **EXACT 4-AP MAKER-FIRST THRESHOLD (`13`)**: for ALL `N : Nat`, Maker wins iff `13 ≤ N`. -/
theorem makerFirst_4AP_iff (N : Nat) :
    MakerWins 4 N true 0 0 ↔ 13 ≤ N := by
  constructor
  · intro hM
    by_cases hle : N ≤ 12
    · exact False.elim (makerWins_not_breakerWins hM
        (breakerWins_mono_N (k := 4) (by decide) hle breakerWins_4_12_mf))
    · omega
  · intro hge
    exact makerWins_mono_N hge makerWins_4_13_mf

/-- **EXACT 4-AP MAKER-FIRST BREAKER CHARACTERIZATION**: for ALL `N : Nat`, Breaker wins iff `N ≤ 12`. -/
theorem breakerWins_4AP_mf_iff (N : Nat) :
    BreakerWins 4 N true 0 0 ↔ N ≤ 12 := by
  rw [breakerWins_iff_not_makerWins 4 N (by decide), makerFirst_4AP_iff N]
  omega

/-- **EXACT 4-AP BREAKER-FIRST THRESHOLD (`17`)**: for ALL `N : Nat`, Maker wins iff `17 ≤ N`. -/
theorem breakerFirst_4AP_iff (N : Nat) :
    MakerWins 4 N false 0 0 ↔ 17 ≤ N := by
  constructor
  · intro hM
    by_cases hle : N ≤ 16
    · exact False.elim (makerWins_not_breakerWins hM
        (breakerWins_mono_N (k := 4) (by decide) hle breakerWins_4_16_bf))
    · omega
  · intro hge
    exact makerWins_mono_N hge makerWins_4_17_bf

/-- **EXACT 4-AP BREAKER-FIRST BREAKER CHARACTERIZATION**: for ALL `N : Nat`, Breaker wins iff `N ≤ 16`. -/
theorem breakerWins_4AP_bf_iff (N : Nat) :
    BreakerWins 4 N false 0 0 ↔ N ≤ 16 := by
  rw [breakerWins_iff_not_makerWins 4 N (by decide), breakerFirst_4AP_iff N]
  omega

/-- **5-AP Erdős-Selfridge Unconditional Breaker Bounds** (`Q14` kernel-verified baseline):
    `#(5-APs in [0, 10)) = 8 < 16 = 2^4` (MF), `#(5-APs in [0, 12)) = 12 < 32 = 2^5` (BF). -/
theorem breakerWins_5_10_mf : BreakerWins 5 10 true 0 0 :=
  erdos_selfridge_breaker_wins (k := 5) (N := 10) (by decide) true (disjointOn_zero 10) (by decide)

theorem breakerWins_5_12_bf : BreakerWins 5 12 false 0 0 :=
  erdos_selfridge_breaker_wins (k := 5) (N := 12) (by decide) false (disjointOn_zero 12) (by decide)

theorem breakerWins_5_mf_le_10 (N : Nat) (hN : N ≤ 10) : BreakerWins 5 N true 0 0 :=
  breakerWins_mono_N (k := 5) (by decide) hN breakerWins_5_10_mf

theorem breakerWins_5_bf_le_12 (N : Nat) (hN : N ≤ 12) : BreakerWins 5 N false 0 0 :=
  breakerWins_mono_N (k := 5) (by decide) hN breakerWins_5_12_bf

/-- **6-AP Erdős-Selfridge Unconditional Breaker Bounds**:
    `#(6-APs in [0, 14)) = 13 < 32 = 2^5` (MF), `#(6-APs in [0, 18)) = 24 < 64 = 2^6` (BF). -/
theorem breakerWins_6_14_mf : BreakerWins 6 14 true 0 0 :=
  erdos_selfridge_breaker_wins (k := 6) (N := 14) (by decide) true (disjointOn_zero 14) (by decide)

theorem breakerWins_6_18_bf : BreakerWins 6 18 false 0 0 :=
  erdos_selfridge_breaker_wins (k := 6) (N := 18) (by decide) false (disjointOn_zero 18) (by decide)

end MakerBreakerKAPMaster
