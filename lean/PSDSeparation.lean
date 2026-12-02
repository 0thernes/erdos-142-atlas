import SheraliAdams1Certs
import PSDSeparationTheory

/-!
# First PSD Lift Separation (`P1 Theorem 5.11`)

Complete, zero-Mathlib Lean 4.35.0 proof of P1 Theorem 5.11:
1. **Equality for `1 ≤ N ≤ 14`**: `SA_1^+(N) = SA_1(N)` for every `1 ≤ N ≤ 14`:
   - `N = 1..6`: attained by rank-1 3-AP-free binary sets (`integral_psd_feasible`).
   - `N = 7, 9, 11, 12, 13, 14`: attained by the mod-7 repeated-residue PSD witness (`mod_odd_psd_feasible`).
   - `N = 8` (`60/13`) and `N = 10` (`166/29`): attained by exact integer SOS PSD witnesses (`sos_psd_feasible`).
2. **Strict separation for every `N ≥ 15`**:
   - `N = 15..21`: 7 kernel-checked rational PSD dual certificates (`dual_sound_psd`), each strictly below `4N/7`.
   - `N ≥ 22`: strong induction by stride-7 block splitting (`SA1PSDFeasible.restrictLeft`/`restrictRight`)
     against `sa1_upper_7`, yielding an explicit uniform rational ceiling `p/q < 4N/7` for EVERY `N ≥ 15`.
3. **15-site bracket**: `25/3 ≤ SA_1^+(15) ≤ 433/51` (mod-9 PSD lower witness + center-cut PSD dual).
4. **Window sandwich & limiting density `1/2`**:
   - `(N + 1)/2 ≤ SA_1^+(N) ≤ (N + L - 1)(L + 1)/(2L)` for all `N ≥ 7`, `L ≥ 1`.
   - Exact rational `ε`-`N` convergence of `SA_1^+(N) / N` to `1/2`.
-/

namespace PSDSeparation

open SheraliAdams1

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ### 1. Exact PSD dual certificates for `N = 15..21` and the `N = 15` center cut -/

def psdDual16 : List (SA1Row × Nat) :=
  [(.cLift 0 6 7, 25), (.cLift 1 2 9, 2156), (.cLift 1 3 2, 738), (.cLift 1 5 3, 749), (.cLift 10 1 6, 844), (.cLift 10 1 9, 419), (.cLift 12 1 15, 89), (.cLift 13 1 9, 1211), (.cLift 2 1 0, 406), (.cLift 2 3 1, 1558), (.cLift 5 1 3, 577), (.cLift 7 3 14, 467), (.cLift 8 1 12, 53), (.cLift 8 3 13, 119), (.cLift 9 2 12, 172), (.cLift 9 3 14, 497), (.psdUniform 9, 945), (.xLift 0 1 1, 1890), (.xLift 0 1 2, 2296), (.xLift 0 2 11, 945), (.xLift 0 2 4, 2296), (.xLift 0 3 13, 945), (.xLift 0 3 15, 945), (.xLift 0 3 3, 1351), (.xLift 0 3 6, 1632), (.xLift 0 4 8, 1890), (.xLift 0 5 0, 1430), (.xLift 0 5 10, 460), (.xLift 0 5 5, 460), (.xLift 0 6 0, 258), (.xLift 0 6 12, 1632), (.xLift 0 7 0, 724), (.xLift 0 7 14, 1166), (.xLift 0 7 7, 1191), (.xLift 1 1 3, 332), (.xLift 1 2 1, 2307), (.xLift 1 2 5, 1141), (.xLift 1 3 1, 1890), (.xLift 1 4 9, 4046), (.xLift 1 5 1, 523), (.xLift 1 5 11, 1367), (.xLift 1 5 6, 1367), (.xLift 1 6 13, 1890), (.xLift 1 7 1, 1724), (.xLift 1 7 15, 166), (.xLift 1 7 8, 1724), (.xLift 10 1 10, 507), (.xLift 10 1 11, 1383), (.xLift 10 2 1, 1890), (.xLift 10 2 10, 986), (.xLift 10 2 14, 325), (.xLift 10 2 3, 1890), (.xLift 11 1 11, 679), (.xLift 11 2 13, 538), (.xLift 11 2 15, 1441), (.xLift 11 2 4, 945), (.xLift 12 1 12, 2062), (.xLift 12 1 5, 1890), (.xLift 13 1 14, 2476), (.xLift 2 1 3, 1558), (.xLift 2 1 4, 332), (.xLift 2 2 13, 945), (.xLift 2 2 15, 945), (.xLift 2 2 6, 1890), (.xLift 2 3 2, 1890), (.xLift 2 4 10, 1890), (.xLift 2 5 12, 116), (.xLift 2 5 2, 829), (.xLift 2 5 7, 1799), (.xLift 2 6 14, 1890), (.xLift 3 1 5, 1326), (.xLift 3 2 7, 277), (.xLift 3 3 6, 233), (.xLift 3 4 11, 449), (.xLift 3 4 3, 2190), (.xLift 3 5 13, 532), (.xLift 3 5 3, 413), (.xLift 3 5 8, 1477), (.xLift 3 6 0, 945), (.xLift 3 6 3, 945), (.xLift 3 6 9, 3101), (.xLift 4 1 5, 564), (.xLift 4 3 4, 1890), (.xLift 4 4 12, 1890), (.xLift 4 5 14, 1799), (.xLift 4 5 4, 91), (.xLift 4 5 9, 1799), (.xLift 5 1 6, 1326), (.xLift 5 2 7, 1613), (.xLift 5 3 5, 1890), (.xLift 5 5 10, 485), (.xLift 5 5 15, 1405), (.xLift 5 5 5, 485), (.xLift 6 1 7, 589), (.xLift 6 1 8, 1024), (.xLift 6 2 8, 866), (.xLift 6 3 6, 1102), (.xLift 6 3 9, 555), (.xLift 6 4 14, 1046), (.xLift 6 4 6, 844), (.xLift 7 1 7, 277), (.xLift 7 3 10, 1890), (.xLift 7 4 15, 449), (.xLift 7 4 7, 1441), (.xLift 8 1 10, 470), (.xLift 8 1 8, 51), (.xLift 8 1 9, 1839), (.xLift 8 2 10, 450), (.xLift 8 2 8, 53), (.xLift 8 3 11, 1890), (.xLift 9 2 0, 945), (.xLift 9 2 13, 792), (.xLift 9 2 2, 945), (.xLift 9 2 9, 2309), (.xLift 9 3 12, 1979), (.xLift 9 3 2, 945)]

private theorem psdDual16_ok : checkDual 16 false 10710 96705 psdDual16 = true := by decide

theorem psd_upper_16 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible 16 D X Y) : 34 * sumX 16 X ≤ 307 * (D : Int) := by
  have hd := dual_sound_psd h psdDual16_ok
  omega

def psdDual17 : List (SA1Row × Nat) :=
  [(.cLift 0 3 2, 161), (.cLift 0 3 8, 70), (.cLift 1 3 2, 360), (.cLift 1 6 11, 198), (.cLift 10 3 14, 196), (.cLift 3 6 5, 138), (.cLift 4 6 8, 165), (.cLift 9 3 14, 360), (.psdUniform 10, 180), (.xLift 0 1 1, 360), (.xLift 0 1 2, 360), (.xLift 0 2 11, 140), (.xLift 0 2 13, 32), (.xLift 0 2 15, 72), (.xLift 0 2 2, 161), (.xLift 0 2 4, 302), (.xLift 0 3 13, 108), (.xLift 0 3 15, 51), (.xLift 0 3 3, 360), (.xLift 0 4 4, 58), (.xLift 0 4 8, 65), (.xLift 0 5 0, 249), (.xLift 0 5 10, 111), (.xLift 0 5 5, 111), (.xLift 0 6 0, 178), (.xLift 0 6 12, 42), (.xLift 0 6 15, 97), (.xLift 0 6 6, 182), (.xLift 0 7 0, 180), (.xLift 0 7 14, 180), (.xLift 0 7 7, 180), (.xLift 0 8 0, 100), (.xLift 0 8 16, 260), (.xLift 0 8 8, 265), (.xLift 1 1 10, 144), (.xLift 1 1 3, 360), (.xLift 1 2 12, 236), (.xLift 1 2 14, 236), (.xLift 1 2 5, 360), (.xLift 1 3 16, 124), (.xLift 1 3 4, 278), (.xLift 1 3 7, 82), (.xLift 1 4 9, 360), (.xLift 1 5 1, 360), (.xLift 1 5 11, 198), (.xLift 1 6 1, 278), (.xLift 1 7 1, 180), (.xLift 1 7 15, 180), (.xLift 1 7 8, 180), (.xLift 10 1 10, 360), (.xLift 10 2 1, 52), (.xLift 10 2 3, 108), (.xLift 10 3 1, 82), (.xLift 10 3 13, 360), (.xLift 10 3 3, 108), (.xLift 11 1 11, 115), (.xLift 11 1 12, 245), (.xLift 11 2 11, 360), (.xLift 11 2 13, 83), (.xLift 11 2 2, 220), (.xLift 11 2 4, 220), (.xLift 12 1 13, 115), (.xLift 12 2 1, 72), (.xLift 12 2 12, 360), (.xLift 12 2 14, 360), (.xLift 12 2 3, 16), (.xLift 12 2 5, 124), (.xLift 13 1 13, 277), (.xLift 13 1 14, 164), (.xLift 13 1 6, 144), (.xLift 14 1 14, 196), (.xLift 14 1 15, 360), (.xLift 2 1 2, 161), (.xLift 2 1 4, 96), (.xLift 2 2 13, 108), (.xLift 2 2 15, 68), (.xLift 2 2 6, 305), (.xLift 2 3 5, 360), (.xLift 2 4 2, 216), (.xLift 2 5 2, 360), (.xLift 2 5 7, 360), (.xLift 2 6 2, 360), (.xLift 2 7 16, 180), (.xLift 2 7 2, 180), (.xLift 2 7 9, 180), (.xLift 3 1 3, 21), (.xLift 3 1 4, 243), (.xLift 3 1 5, 117), (.xLift 3 2 16, 236), (.xLift 3 2 7, 198), (.xLift 3 3 9, 224), (.xLift 3 4 11, 198), (.xLift 3 4 3, 162), (.xLift 3 5 13, 37), (.xLift 3 5 3, 107), (.xLift 3 5 8, 323), (.xLift 3 6 15, 218), (.xLift 3 6 3, 91), (.xLift 3 6 9, 45), (.xLift 4 2 6, 55), (.xLift 4 2 8, 30), (.xLift 4 4 12, 174), (.xLift 4 4 4, 186), (.xLift 4 4 8, 186), (.xLift 4 5 14, 360), (.xLift 4 5 9, 360), (.xLift 4 6 1, 82), (.xLift 4 6 10, 242), (.xLift 4 6 16, 118), (.xLift 4 6 4, 118), (.xLift 5 1 6, 360), (.xLift 5 2 7, 162), (.xLift 5 3 11, 360), (.xLift 5 4 13, 222), (.xLift 5 4 5, 138), (.xLift 5 5 15, 360), (.xLift 5 5 5, 138), (.xLift 6 1 8, 16), (.xLift 6 2 6, 20), (.xLift 6 2 8, 309), (.xLift 6 3 6, 136), (.xLift 6 4 10, 340), (.xLift 6 4 14, 216), (.xLift 6 5 11, 81), (.xLift 6 5 16, 279), (.xLift 6 5 6, 81), (.xLift 7 1 7, 52), (.xLift 7 1 8, 292), (.xLift 7 2 9, 146), (.xLift 7 3 7, 360), (.xLift 7 4 7, 360), (.xLift 8 1 10, 216), (.xLift 8 1 9, 68), (.xLift 8 3 14, 360), (.xLift 9 1 9, 76), (.xLift 9 2 0, 220), (.xLift 9 2 9, 138), (.xLift 9 3 0, 140), (.xLift 9 3 12, 263), (.xLift 9 3 9, 97)]

private theorem psdDual17_ok : checkDual 17 false 2224 21296 psdDual17 = true := by decide

theorem psd_upper_17 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible 17 D X Y) : 139 * sumX 17 X ≤ 1331 * (D : Int) := by
  have hd := dual_sound_psd h psdDual17_ok
  omega

def psdDual18 : List (SA1Row × Nat) :=
  [(.cLift 1 1 0, 24), (.cLift 10 1 13, 7), (.cLift 15 1 14, 36), (.cLift 2 4 4, 1), (.cLift 3 1 6, 12), (.psdUniform 10, 28), (.xLift 0 1 0, 52), (.xLift 0 1 1, 28), (.xLift 0 1 2, 28), (.xLift 0 2 11, 56), (.xLift 0 2 13, 20), (.xLift 0 2 15, 28), (.xLift 0 2 4, 56), (.xLift 0 3 15, 4), (.xLift 0 3 3, 64), (.xLift 0 3 6, 4), (.xLift 0 4 17, 20), (.xLift 0 4 8, 6), (.xLift 0 5 0, 28), (.xLift 0 5 10, 28), (.xLift 0 5 5, 28), (.xLift 0 6 0, 24), (.xLift 0 6 12, 28), (.xLift 0 6 15, 4), (.xLift 0 6 6, 28), (.xLift 0 7 0, 28), (.xLift 0 7 14, 28), (.xLift 0 7 7, 28), (.xLift 0 8 0, 42), (.xLift 0 8 16, 14), (.xLift 0 8 8, 8), (.xLift 1 1 3, 48), (.xLift 1 2 1, 8), (.xLift 1 2 12, 56), (.xLift 1 2 14, 56), (.xLift 1 2 5, 48), (.xLift 1 3 7, 56), (.xLift 1 5 1, 56), (.xLift 1 6 13, 56), (.xLift 1 7 1, 28), (.xLift 1 7 15, 28), (.xLift 1 7 8, 28), (.xLift 1 8 1, 30), (.xLift 1 8 17, 26), (.xLift 1 8 9, 26), (.xLift 10 1 10, 18), (.xLift 10 2 10, 38), (.xLift 10 3 10, 4), (.xLift 10 3 13, 22), (.xLift 10 3 16, 34), (.xLift 11 1 11, 25), (.xLift 11 1 12, 31), (.xLift 11 2 11, 38), (.xLift 11 3 11, 16), (.xLift 11 3 14, 40), (.xLift 11 3 17, 24), (.xLift 12 1 13, 32), (.xLift 12 2 12, 24), (.xLift 12 2 14, 32), (.xLift 12 2 16, 32), (.xLift 13 1 14, 24), (.xLift 13 2 13, 56), (.xLift 13 2 2, 28), (.xLift 13 2 4, 28), (.xLift 13 2 6, 48), (.xLift 14 1 14, 28), (.xLift 14 1 15, 40), (.xLift 15 1 15, 8), (.xLift 15 1 16, 8), (.xLift 15 1 17, 48), (.xLift 2 1 3, 8), (.xLift 2 2 13, 8), (.xLift 2 2 2, 1), (.xLift 2 2 6, 17), (.xLift 2 3 5, 56), (.xLift 2 4 10, 18), (.xLift 2 4 2, 38), (.xLift 2 5 2, 56), (.xLift 2 6 17, 28), (.xLift 2 6 2, 56), (.xLift 2 7 16, 28), (.xLift 2 7 2, 28), (.xLift 2 7 9, 28), (.xLift 3 1 3, 8), (.xLift 3 1 4, 40), (.xLift 3 2 16, 56), (.xLift 3 2 7, 18), (.xLift 3 4 11, 18), (.xLift 3 4 3, 38), (.xLift 3 5 13, 28), (.xLift 3 5 3, 28), (.xLift 3 5 8, 28), (.xLift 3 6 0, 16), (.xLift 3 6 3, 52), (.xLift 3 6 9, 4), (.xLift 3 7 10, 28), (.xLift 3 7 17, 28), (.xLift 3 7 3, 28), (.xLift 4 1 5, 16), (.xLift 4 1 6, 52), (.xLift 4 2 17, 8), (.xLift 4 2 8, 16), (.xLift 4 3 10, 19), (.xLift 4 4 12, 22), (.xLift 4 4 4, 34), (.xLift 4 5 14, 28), (.xLift 4 5 4, 28), (.xLift 4 5 9, 28), (.xLift 4 6 1, 56), (.xLift 4 6 16, 18), (.xLift 4 6 4, 38), (.xLift 5 1 7, 24), (.xLift 5 2 7, 14), (.xLift 5 2 9, 2), (.xLift 5 4 13, 2), (.xLift 5 4 5, 54), (.xLift 5 5 15, 56), (.xLift 5 6 11, 8), (.xLift 5 6 17, 8), (.xLift 5 6 5, 48), (.xLift 6 1 7, 32), (.xLift 6 1 8, 2), (.xLift 6 2 8, 38), (.xLift 6 3 9, 56), (.xLift 6 4 14, 18), (.xLift 6 4 6, 38), (.xLift 6 5 11, 28), (.xLift 6 5 16, 28), (.xLift 6 5 6, 28), (.xLift 7 1 8, 22), (.xLift 7 1 9, 34), (.xLift 7 2 9, 6), (.xLift 7 3 10, 37), (.xLift 7 4 15, 18), (.xLift 7 4 7, 38), (.xLift 7 5 12, 28), (.xLift 7 5 17, 28), (.xLift 7 5 7, 28), (.xLift 8 1 10, 18), (.xLift 8 3 8, 56), (.xLift 8 4 8, 34), (.xLift 9 1 10, 38), (.xLift 9 2 9, 50), (.xLift 9 3 0, 4), (.xLift 9 3 15, 52), (.xLift 9 4 0, 36), (.xLift 9 4 9, 4)]

private theorem psdDual18_ok : checkDual 18 false 294 2960 psdDual18 = true := by decide

theorem psd_upper_18 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible 18 D X Y) : 147 * sumX 18 X ≤ 1480 * (D : Int) := by
  have hd := dual_sound_psd h psdDual18_ok
  omega

def psdDual19 : List (SA1Row × Nat) :=
  [(.cLift 3 3 0, 92408), (.cLift 9 3 18, 154956), (.psdUniform 11, 115128), (.xLift 0 1 0, 47665), (.xLift 0 1 1, 182591), (.xLift 0 1 11, 138320), (.xLift 0 1 2, 47665), (.xLift 0 2 0, 134926), (.xLift 0 2 13, 34016), (.xLift 0 2 15, 34016), (.xLift 0 2 4, 95330), (.xLift 0 3 0, 207536), (.xLift 0 3 17, 45968), (.xLift 0 3 3, 115128), (.xLift 0 3 6, 115128), (.xLift 0 4 17, 79984), (.xLift 0 4 8, 44934), (.xLift 0 5 0, 115128), (.xLift 0 5 10, 115128), (.xLift 0 5 5, 115128), (.xLift 0 6 12, 230256), (.xLift 0 7 0, 115128), (.xLift 0 7 14, 115128), (.xLift 0 7 7, 115128), (.xLift 0 8 0, 145337), (.xLift 0 8 16, 84919), (.xLift 0 8 8, 39985), (.xLift 0 9 0, 83854), (.xLift 0 9 18, 146402), (.xLift 0 9 9, 238810), (.xLift 1 1 3, 156068), (.xLift 1 2 1, 37094), (.xLift 1 2 12, 184288), (.xLift 1 2 14, 130008), (.xLift 1 2 16, 69160), (.xLift 1 2 18, 84040), (.xLift 1 2 3, 37094), (.xLift 1 2 5, 193162), (.xLift 1 3 1, 50124), (.xLift 1 3 16, 15544), (.xLift 1 3 4, 169688), (.xLift 1 3 7, 60568), (.xLift 1 4 9, 36518), (.xLift 1 5 1, 45968), (.xLift 1 5 11, 45968), (.xLift 1 5 6, 184288), (.xLift 1 6 13, 110692), (.xLift 1 6 16, 15544), (.xLift 1 6 7, 119564), (.xLift 1 7 1, 92144), (.xLift 1 7 15, 92144), (.xLift 1 7 8, 138112), (.xLift 1 8 1, 96869), (.xLift 1 8 17, 133387), (.xLift 1 8 9, 96869), (.xLift 10 1 10, 4050), (.xLift 10 1 11, 97870), (.xLift 10 2 10, 226206), (.xLift 10 3 1, 119564), (.xLift 10 3 10, 15544), (.xLift 10 3 13, 214712), (.xLift 10 4 1, 100248), (.xLift 10 4 10, 4050), (.xLift 11 1 11, 58472), (.xLift 11 1 12, 73914), (.xLift 11 2 0, 91936), (.xLift 11 2 11, 129144), (.xLift 11 2 2, 81112), (.xLift 11 3 14, 230256), (.xLift 12 1 13, 156342), (.xLift 12 2 12, 230256), (.xLift 12 2 3, 45968), (.xLift 12 2 5, 45968), (.xLift 12 3 1, 45968), (.xLift 12 3 15, 230256), (.xLift 12 3 18, 154956), (.xLift 13 1 14, 73914), (.xLift 13 2 0, 104304), (.xLift 13 2 13, 177182), (.xLift 13 2 15, 53074), (.xLift 13 2 17, 53074), (.xLift 13 2 2, 69160), (.xLift 13 2 4, 150272), (.xLift 13 2 6, 184288), (.xLift 14 1 14, 50194), (.xLift 14 1 15, 106148), (.xLift 14 2 14, 180062), (.xLift 14 2 18, 50194), (.xLift 14 2 3, 54280), (.xLift 14 2 5, 54280), (.xLift 15 1 15, 124108), (.xLift 16 1 16, 90031), (.xLift 16 1 17, 140225), (.xLift 16 1 18, 90031), (.xLift 16 1 7, 138320), (.xLift 2 1 3, 74188), (.xLift 2 1 4, 134926), (.xLift 2 2 13, 45968), (.xLift 2 2 15, 45968), (.xLift 2 2 6, 230256), (.xLift 2 3 17, 150272), (.xLift 2 3 2, 27128), (.xLift 2 3 5, 192304), (.xLift 2 3 8, 5412), (.xLift 2 5 2, 230256), (.xLift 2 6 14, 32540), (.xLift 2 6 2, 197716), (.xLift 2 7 16, 115128), (.xLift 2 7 2, 115128), (.xLift 2 7 9, 115128), (.xLift 2 8 10, 113103), (.xLift 2 8 18, 113103), (.xLift 2 8 2, 117153), (.xLift 3 1 4, 21142), (.xLift 3 2 16, 60848), (.xLift 3 2 18, 91936), (.xLift 3 2 7, 101112), (.xLift 3 4 11, 101112), (.xLift 3 4 3, 129144), (.xLift 3 5 3, 230256), (.xLift 3 6 15, 115128), (.xLift 3 6 3, 115128), (.xLift 3 6 9, 115128), (.xLift 3 7 10, 138112), (.xLift 3 7 17, 92144), (.xLift 3 7 3, 92144), (.xLift 4 1 5, 209114), (.xLift 4 2 8, 79970), (.xLift 4 3 10, 230256), (.xLift 4 4 12, 124904), (.xLift 4 4 4, 105352), (.xLift 4 5 14, 115128), (.xLift 4 5 4, 115128), (.xLift 4 5 9, 115128), (.xLift 4 6 1, 10444), (.xLift 4 6 16, 214712), (.xLift 4 7 11, 115128), (.xLift 4 7 18, 115128), (.xLift 4 7 4, 115128), (.xLift 5 1 6, 21142), (.xLift 5 1 7, 129144), (.xLift 5 2 9, 86696), (.xLift 5 3 8, 32540), (.xLift 5 4 13, 123214), (.xLift 5 4 5, 107042), (.xLift 5 5 15, 230256), (.xLift 5 6 11, 190264), (.xLift 5 6 17, 39992), (.xLift 5 6 2, 10824), (.xLift 5 6 5, 39992), (.xLift 6 1 7, 79970), (.xLift 6 1 8, 150286), (.xLift 6 3 9, 230256), (.xLift 6 4 6, 230256), (.xLift 6 5 16, 230256), (.xLift 6 6 18, 230256), (.xLift 7 1 9, 62986), (.xLift 7 2 9, 80574), (.xLift 7 4 15, 101112), (.xLift 7 4 7, 129144), (.xLift 7 5 12, 184288), (.xLift 7 5 17, 45968), (.xLift 7 5 7, 45968), (.xLift 8 1 10, 82453), (.xLift 8 1 8, 147803), (.xLift 8 1 9, 19467), (.xLift 8 3 8, 197716), (.xLift 8 4 8, 105352), (.xLift 8 5 13, 115128), (.xLift 8 5 18, 115128), (.xLift 8 5 8, 115128), (.xLift 9 1 10, 128336), (.xLift 9 2 11, 42640), (.xLift 9 2 9, 107042)]

private theorem psdDual19_ok : checkDual 19 false 1360450 14425216 psdDual19 = true := by decide

theorem psd_upper_19 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible 19 D X Y) : 52325 * sumX 19 X ≤ 554816 * (D : Int) := by
  have hd := dual_sound_psd h psdDual19_ok
  omega

def psdDual20 : List (SA1Row × Nat) :=
  [(.cLift 13 3 10, 1096), (.cLift 3 3 0, 1224), (.psdUniform 11, 1520), (.xLift 0 1 0, 3040), (.xLift 0 1 11, 1072), (.xLift 0 2 13, 2504), (.xLift 0 2 15, 562), (.xLift 0 2 17, 1546), (.xLift 0 2 19, 562), (.xLift 0 2 4, 2740), (.xLift 0 3 0, 2744), (.xLift 0 3 13, 536), (.xLift 0 3 3, 1520), (.xLift 0 3 6, 1520), (.xLift 0 4 17, 984), (.xLift 0 4 4, 300), (.xLift 0 5 0, 1520), (.xLift 0 5 10, 1520), (.xLift 0 5 5, 1520), (.xLift 0 6 12, 3040), (.xLift 0 7 0, 1520), (.xLift 0 7 14, 1520), (.xLift 0 7 7, 1520), (.xLift 0 8 0, 1520), (.xLift 0 8 16, 1520), (.xLift 0 8 8, 1520), (.xLift 0 9 0, 2132), (.xLift 0 9 18, 908), (.xLift 0 9 9, 2132), (.xLift 1 1 1, 2175), (.xLift 1 1 2, 865), (.xLift 1 1 3, 865), (.xLift 1 2 14, 1520), (.xLift 1 2 5, 3040), (.xLift 1 3 15, 1364), (.xLift 1 3 16, 1520), (.xLift 1 3 18, 144), (.xLift 1 3 4, 3040), (.xLift 1 4 9, 2194), (.xLift 1 5 1, 1456), (.xLift 1 5 11, 512), (.xLift 1 5 6, 64), (.xLift 1 6 1, 3040), (.xLift 1 6 18, 1376), (.xLift 1 7 1, 838), (.xLift 1 7 15, 838), (.xLift 1 7 8, 2202), (.xLift 1 8 1, 423), (.xLift 1 8 17, 2617), (.xLift 1 8 9, 423), (.xLift 1 9 1, 972), (.xLift 1 9 10, 2068), (.xLift 1 9 19, 2068), (.xLift 10 1 10, 1218), (.xLift 10 1 11, 216), (.xLift 10 1 12, 12), (.xLift 10 2 10, 628), (.xLift 10 3 10, 1096), (.xLift 10 4 10, 2214), (.xLift 11 1 12, 2812), (.xLift 11 2 11, 2566), (.xLift 11 3 11, 912), (.xLift 11 3 17, 2056), (.xLift 11 4 0, 1968), (.xLift 11 4 11, 474), (.xLift 11 4 2, 1968), (.xLift 12 1 13, 228), (.xLift 12 2 1, 1520), (.xLift 12 2 12, 3040), (.xLift 12 2 3, 1520), (.xLift 12 3 15, 3040), (.xLift 12 3 3, 1520), (.xLift 12 3 4, 604), (.xLift 13 1 13, 186), (.xLift 13 1 14, 2626), (.xLift 13 2 13, 2854), (.xLift 13 2 6, 1968), (.xLift 13 3 13, 1520), (.xLift 13 3 16, 1520), (.xLift 13 3 19, 1520), (.xLift 14 1 15, 414), (.xLift 14 2 14, 3040), (.xLift 14 2 5, 1520), (.xLift 15 1 16, 2626), (.xLift 15 2 0, 510), (.xLift 15 2 15, 3040), (.xLift 15 2 2, 510), (.xLift 15 2 4, 510), (.xLift 15 2 6, 1072), (.xLift 16 1 16, 246), (.xLift 16 1 17, 168), (.xLift 16 1 18, 2794), (.xLift 17 1 17, 39), (.xLift 17 1 18, 39), (.xLift 17 1 19, 3001), (.xLift 17 1 8, 1072), (.xLift 2 1 3, 1310), (.xLift 2 1 4, 300), (.xLift 2 2 13, 536), (.xLift 2 2 6, 2842), (.xLift 2 3 2, 1976), (.xLift 2 3 5, 1064), (.xLift 2 3 8, 1064), (.xLift 2 4 6, 198), (.xLift 2 5 2, 3040), (.xLift 2 6 14, 3040), (.xLift 2 6 17, 984), (.xLift 2 7 16, 1520), (.xLift 2 7 2, 1520), (.xLift 2 7 9, 1520), (.xLift 2 8 10, 413), (.xLift 2 8 18, 413), (.xLift 2 8 2, 2627), (.xLift 3 1 4, 1430), (.xLift 3 2 16, 1520), (.xLift 3 2 18, 1520), (.xLift 3 2 7, 3040), (.xLift 3 3 9, 2280), (.xLift 3 4 11, 216), (.xLift 3 5 3, 2504), (.xLift 3 5 8, 536), (.xLift 3 6 15, 760), (.xLift 3 6 3, 760), (.xLift 3 7 10, 1520), (.xLift 3 7 17, 1520), (.xLift 3 7 3, 1520), (.xLift 3 8 11, 1175), (.xLift 3 8 19, 1391), (.xLift 3 8 3, 1649), (.xLift 4 1 5, 1610), (.xLift 4 1 6, 198), (.xLift 4 2 19, 1968), (.xLift 4 2 8, 2740), (.xLift 4 4 12, 2436), (.xLift 4 5 4, 3040), (.xLift 4 6 10, 2280), (.xLift 4 6 16, 760), (.xLift 4 6 4, 760), (.xLift 4 7 11, 1894), (.xLift 4 7 18, 1146), (.xLift 4 7 4, 1146), (.xLift 5 1 6, 1232), (.xLift 5 2 9, 660), (.xLift 5 3 8, 912), (.xLift 5 4 13, 2854), (.xLift 5 4 5, 186), (.xLift 5 5 15, 3040), (.xLift 5 6 11, 36), (.xLift 5 6 17, 36), (.xLift 5 6 5, 3004), (.xLift 5 7 12, 1520), (.xLift 5 7 19, 1520), (.xLift 5 7 5, 1520), (.xLift 6 1 7, 1808), (.xLift 6 2 8, 300), (.xLift 6 3 9, 760), (.xLift 6 4 14, 198), (.xLift 6 4 6, 2842), (.xLift 6 5 11, 1232), (.xLift 6 5 16, 1808), (.xLift 6 5 6, 1232), (.xLift 6 6 1, 1520), (.xLift 6 6 18, 3040), (.xLift 7 1 7, 1232), (.xLift 7 2 7, 1148), (.xLift 7 3 10, 3040), (.xLift 7 4 7, 1676), (.xLift 7 5 12, 1520), (.xLift 7 5 17, 1520), (.xLift 7 5 7, 1520), (.xLift 7 6 7, 3040), (.xLift 8 1 8, 2162), (.xLift 8 1 9, 878), (.xLift 8 2 10, 578), (.xLift 8 2 12, 604), (.xLift 8 3 11, 2128), (.xLift 8 5 13, 1100), (.xLift 8 5 18, 564), (.xLift 8 5 8, 1404), (.xLift 9 1 10, 601), (.xLift 9 1 11, 1005), (.xLift 9 1 9, 1561), (.xLift 9 2 11, 474), (.xLift 9 3 9, 2280), (.xLift 9 4 13, 186), (.xLift 9 5 14, 1520), (.xLift 9 5 19, 1520), (.xLift 9 5 9, 1520)]

private theorem psdDual20_ok : checkDual 20 false 16936 188560 psdDual20 = true := by decide

theorem psd_upper_20 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible 20 D X Y) : 2117 * sumX 20 X ≤ 23570 * (D : Int) := by
  have hd := dual_sound_psd h psdDual20_ok
  omega

def psdDual21 : List (SA1Row × Nat) :=
  [(.psdUniform 12, 43092), (.xLift 0 1 0, 43092), (.xLift 0 1 1, 43092), (.xLift 0 1 17, 23736), (.xLift 0 1 2, 43092), (.xLift 0 10 0, 59776), (.xLift 0 10 10, 26408), (.xLift 0 10 20, 26408), (.xLift 0 2 13, 62448), (.xLift 0 2 15, 15868), (.xLift 0 2 4, 86184), (.xLift 0 3 0, 43092), (.xLift 0 3 17, 3488), (.xLift 0 3 3, 43092), (.xLift 0 3 6, 43092), (.xLift 0 4 17, 43092), (.xLift 0 4 19, 39604), (.xLift 0 4 8, 33100), (.xLift 0 5 5, 70316), (.xLift 0 6 12, 86184), (.xLift 0 7 0, 43092), (.xLift 0 7 14, 43092), (.xLift 0 7 7, 43092), (.xLift 0 8 0, 53084), (.xLift 0 8 16, 33100), (.xLift 0 9 0, 43092), (.xLift 0 9 18, 43092), (.xLift 0 9 9, 43092), (.xLift 1 1 12, 57048), (.xLift 1 2 1, 86184), (.xLift 1 2 14, 72295), (.xLift 1 2 16, 34983), (.xLift 1 2 18, 49551), (.xLift 1 3 1, 33020), (.xLift 1 3 4, 53164), (.xLift 1 3 7, 33020), (.xLift 1 4 20, 48872), (.xLift 1 5 1, 50376), (.xLift 1 5 11, 35808), (.xLift 1 5 6, 35808), (.xLift 1 6 1, 20144), (.xLift 1 6 13, 66040), (.xLift 1 6 18, 14568), (.xLift 1 7 1, 48062), (.xLift 1 7 15, 38122), (.xLift 1 7 8, 38122), (.xLift 1 8 1, 31224), (.xLift 1 8 17, 31224), (.xLift 1 8 9, 54960), (.xLift 1 9 1, 43092), (.xLift 1 9 10, 43092), (.xLift 1 9 19, 43092), (.xLift 10 1 10, 57716), (.xLift 10 1 11, 21472), (.xLift 10 1 12, 6132), (.xLift 10 2 12, 22336), (.xLift 10 5 15, 30072), (.xLift 10 5 20, 33368), (.xLift 11 1 11, 58580), (.xLift 11 1 13, 2756), (.xLift 11 2 0, 23736), (.xLift 11 2 11, 24848), (.xLift 11 3 11, 43092), (.xLift 11 4 0, 46580), (.xLift 11 4 11, 49544), (.xLift 12 1 12, 48554), (.xLift 12 1 13, 34874), (.xLift 12 2 14, 15294), (.xLift 12 3 15, 86184), (.xLift 12 4 1, 29136), (.xLift 12 4 12, 70894), (.xLift 12 4 3, 29136), (.xLift 13 1 14, 51310), (.xLift 13 1 4, 5152), (.xLift 13 2 13, 86184), (.xLift 13 2 4, 18584), (.xLift 13 3 13, 10072), (.xLift 13 3 16, 76112), (.xLift 13 3 19, 10072), (.xLift 14 1 15, 34874), (.xLift 14 2 1, 13889), (.xLift 14 2 14, 70890), (.xLift 14 2 18, 15294), (.xLift 14 2 3, 8109), (.xLift 14 2 5, 13889), (.xLift 14 3 14, 43092), (.xLift 14 3 17, 43092), (.xLift 14 3 20, 43092), (.xLift 14 3 3, 5780), (.xLift 15 1 15, 12710), (.xLift 15 1 16, 38600), (.xLift 15 2 15, 73474), (.xLift 15 2 19, 12710), (.xLift 15 2 2, 62448), (.xLift 15 2 4, 24508), (.xLift 15 2 6, 64112), (.xLift 15 2 8, 9940), (.xLift 16 1 16, 47584), (.xLift 16 1 18, 12710), (.xLift 16 2 1, 8176), (.xLift 16 2 16, 5298), (.xLift 16 2 18, 5298), (.xLift 16 2 20, 80886), (.xLift 16 2 3, 13956), (.xLift 16 2 5, 22744), (.xLift 16 2 7, 71616), (.xLift 17 1 17, 73474), (.xLift 17 1 8, 14568), (.xLift 18 1 19, 86184), (.xLift 18 1 3, 14568), (.xLift 2 1 3, 86184), (.xLift 2 2 15, 7868), (.xLift 2 2 6, 79664), (.xLift 2 3 5, 86184), (.xLift 2 4 10, 11440), (.xLift 2 4 2, 6520), (.xLift 2 5 2, 29136), (.xLift 2 5 7, 33312), (.xLift 2 6 2, 86184), (.xLift 2 7 16, 43092), (.xLift 2 7 2, 43092), (.xLift 2 7 9, 43092), (.xLift 2 8 10, 34112), (.xLift 2 8 18, 52072), (.xLift 2 8 2, 34112), (.xLift 2 9 11, 43092), (.xLift 2 9 2, 43092), (.xLift 2 9 20, 43092), (.xLift 3 1 5, 86184), (.xLift 3 2 7, 83824), (.xLift 3 4 7, 2360), (.xLift 3 5 13, 43092), (.xLift 3 5 3, 43092), (.xLift 3 5 8, 43092), (.xLift 3 6 15, 43092), (.xLift 3 6 20, 22744), (.xLift 3 6 3, 43092), (.xLift 3 6 9, 43092), (.xLift 3 7 10, 47726), (.xLift 3 7 17, 38458), (.xLift 3 7 3, 38458), (.xLift 3 8 11, 25604), (.xLift 3 8 19, 11036), (.xLift 3 8 3, 60580), (.xLift 4 1 15, 14204), (.xLift 4 1 6, 6520), (.xLift 4 2 19, 22072), (.xLift 4 2 8, 50564), (.xLift 4 4 12, 15290), (.xLift 4 4 8, 2520), (.xLift 4 5 14, 16350), (.xLift 4 5 4, 64682), (.xLift 4 5 9, 21502), (.xLift 4 6 10, 43092), (.xLift 4 6 16, 43092), (.xLift 4 6 4, 43092), (.xLift 4 7 11, 43092), (.xLift 4 7 18, 43092), (.xLift 4 7 4, 43092), (.xLift 4 8 20, 15290), (.xLift 4 8 4, 70894), (.xLift 5 1 16, 14568), (.xLift 5 1 6, 79664), (.xLift 5 1 7, 2360), (.xLift 5 2 20, 14568), (.xLift 5 2 9, 6996), (.xLift 5 3 11, 43092), (.xLift 5 4 13, 46590), (.xLift 5 4 5, 39594), (.xLift 5 4 9, 39594), (.xLift 5 5 15, 56112), (.xLift 5 5 5, 15868), (.xLift 5 6 0, 15868), (.xLift 5 6 17, 43092), (.xLift 5 6 5, 43092), (.xLift 5 7 12, 43092), (.xLift 5 7 19, 43092), (.xLift 5 7 5, 43092), (.xLift 6 1 17, 18584), (.xLift 6 1 6, 4160), (.xLift 6 1 8, 15730), (.xLift 6 2 8, 15730), (.xLift 6 3 9, 86184), (.xLift 6 4 10, 37372), (.xLift 6 4 14, 48812), (.xLift 6 4 6, 37372), (.xLift 6 5 11, 14568), (.xLift 6 5 16, 71616), (.xLift 6 6 18, 86184), (.xLift 6 7 13, 43092), (.xLift 6 7 20, 43092), (.xLift 6 7 6, 43092), (.xLift 7 1 8, 70454), (.xLift 7 2 9, 79188), (.xLift 7 3 10, 86184), (.xLift 7 4 11, 4716), (.xLift 7 4 15, 7076), (.xLift 7 4 7, 79108), (.xLift 7 5 12, 35728), (.xLift 7 5 17, 50456), (.xLift 7 5 7, 17144), (.xLift 7 6 19, 66040), (.xLift 7 6 2, 23736), (.xLift 7 6 7, 20144), (.xLift 8 1 10, 70454), (.xLift 8 1 9, 15730), (.xLift 8 3 11, 43092), (.xLift 8 4 12, 15290), (.xLift 8 4 8, 53084), (.xLift 8 5 18, 71616), (.xLift 8 6 8, 86184), (.xLift 9 1 11, 6996), (.xLift 9 5 14, 24166), (.xLift 9 5 19, 62018), (.xLift 9 5 9, 24166)]

private theorem psdDual21_ok : checkDual 21 false 533520 6205248 psdDual21 = true := by decide

theorem psd_upper_21 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible 21 D X Y) : 65 * sumX 21 X ≤ 756 * (D : Int) := by
  have hd := dual_sound_psd h psdDual21_ok
  omega

def psdCenterDual15 : List (SA1Row × Nat) :=
  [(.cLift 0 1 7, 660), (.cLift 0 2 7, 204), (.cLift 0 6 10, 198), (.cLift 1 2 0, 1101), (.cLift 10 1 13, 240), (.cLift 2 4 0, 1203), (.cLift 3 1 8, 597), (.cLift 3 3 4, 378), (.cLift 4 3 0, 180), (.cLift 4 5 7, 180), (.cLift 5 3 9, 176), (.cLift 5 4 8, 165), (.cLift 7 1 4, 290), (.cLift 7 2 13, 1090), (.cLift 8 1 5, 102), (.cLift 8 3 12, 580), (.cLift 9 1 6, 432), (.psdCut 17 [-2, -2, -2, -2, -2, -2, -2, -3, -2, -2, -2, -2, -2, -2, -2], 108), (.xLift 0 1 0, 1101), (.xLift 0 1 1, 864), (.xLift 0 1 9, 204), (.xLift 0 2 0, 573), (.xLift 0 2 11, 432), (.xLift 0 2 2, 393), (.xLift 0 2 4, 471), (.xLift 0 2 9, 228), (.xLift 0 3 0, 1368), (.xLift 0 3 13, 432), (.xLift 0 3 3, 597), (.xLift 0 4 8, 864), (.xLift 0 5 0, 1965), (.xLift 0 5 10, 480), (.xLift 0 6 0, 699), (.xLift 0 6 12, 165), (.xLift 0 7 0, 864), (.xLift 0 7 7, 1476), (.xLift 1 1 10, 378), (.xLift 1 2 1, 573), (.xLift 1 2 10, 54), (.xLift 1 2 12, 432), (.xLift 1 2 14, 432), (.xLift 1 2 3, 291), (.xLift 1 2 5, 87), (.xLift 1 3 4, 864), (.xLift 1 3 7, 434), (.xLift 1 4 5, 204), (.xLift 1 4 9, 660), (.xLift 1 5 11, 432), (.xLift 1 5 6, 864), (.xLift 1 6 13, 864), (.xLift 1 6 7, 1522), (.xLift 10 1 10, 252), (.xLift 10 1 11, 39), (.xLift 10 2 10, 810), (.xLift 10 2 3, 432), (.xLift 10 2 5, 432), (.xLift 11 1 11, 1405), (.xLift 11 1 4, 432), (.xLift 12 1 12, 842), (.xLift 12 1 13, 262), (.xLift 12 1 14, 602), (.xLift 2 1 3, 864), (.xLift 2 2 13, 432), (.xLift 2 2 6, 378), (.xLift 2 3 5, 864), (.xLift 2 4 2, 486), (.xLift 2 5 2, 864), (.xLift 2 5 7, 1296), (.xLift 2 6 2, 864), (.xLift 3 1 4, 378), (.xLift 3 1 5, 486), (.xLift 3 3 6, 267), (.xLift 3 3 9, 864), (.xLift 3 4 11, 432), (.xLift 3 4 3, 432), (.xLift 3 4 7, 864), (.xLift 3 5 3, 432), (.xLift 3 5 8, 1029), (.xLift 4 1 6, 864), (.xLift 4 3 10, 192), (.xLift 4 3 4, 672), (.xLift 4 4 12, 432), (.xLift 4 4 8, 887), (.xLift 4 5 14, 212), (.xLift 4 5 4, 652), (.xLift 4 5 9, 652), (.xLift 5 1 7, 1116), (.xLift 5 2 7, 180), (.xLift 5 3 5, 864), (.xLift 5 4 13, 586), (.xLift 5 4 5, 278), (.xLift 6 1 6, 180), (.xLift 6 2 6, 684), (.xLift 6 3 12, 699), (.xLift 6 3 9, 165), (.xLift 6 4 14, 54), (.xLift 6 4 6, 810), (.xLift 7 1 7, 1296), (.xLift 7 3 10, 1104), (.xLift 8 1 8, 739), (.xLift 8 1 9, 466), (.xLift 8 2 1, 432), (.xLift 8 2 8, 125), (.xLift 8 3 1, 432), (.xLift 8 3 11, 432), (.xLift 8 3 14, 432), (.xLift 8 3 8, 432), (.xLift 9 1 10, 255), (.xLift 9 1 11, 318), (.xLift 9 1 9, 143), (.xLift 9 2 0, 432), (.xLift 9 2 13, 789), (.xLift 9 2 2, 432), (.xLift 9 2 9, 579)]

private theorem psdCenterDual15_ok : checkDual 15 false 5508 46764 psdCenterDual15 = true := by decide

/-- Upper half of the 15-site bracket: `SA_1^+(15) ≤ 433/51`. -/
theorem psd_upper_15_center {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible 15 D X Y) : 51 * sumX 15 X ≤ 433 * (D : Int) := by
  have hd := dual_sound_psd h psdCenterDual15_ok
  omega

/-! ### 2. Exact integer SOS PSD witnesses for `N = 8` (`60/13`) and `N = 10` (`166/29`) -/

def sosVec8 : List Int :=
  [9, 8, 5, 8, 8, 5, 8, 9, 6, 3, 4, 6, 5, 4, 5, 2, 5, 4, 3, 5, 4, 3, 2, 0, 3, 5, 5, 2, 4, 6, 3, 5, 4, 2, 3, 6]

def sosFactors8 : List (Int × List Int) := [
  (1026, [13, 9, 8, 5, 8, 8, 5, 8, 9]),
  (114, [0, 18, 3, -3, -10, 3, 10, -10, -8]),
  (494, [0, 0, 9, -3, 1, -3, -1, 1, -4]),
  (247, [0, 0, 0, 12, -1, -6, -8, -1, 4]),
  (171, [0, 0, 0, 0, 13, 2, -2, -11, 0]),
  (18, [0, 0, 0, 0, 0, 38, -25, 12, -26]),
  (1404, [0, 0, 0, 0, 0, 0, 1, -2, -2])
]

private theorem sosVec8_lin : checkPrimalSA1 8 13 sosVec8 = true := by decide
private theorem sosVec8_psd : checkSOS 8 13 sosVec8 13338 sosFactors8 = true := by decide

theorem psd_witness_8 : SA1PSDFeasible 8 13 (vecX sosVec8) (vecY 8 sosVec8) :=
  sos_psd_feasible sosVec8_lin sosVec8_psd

theorem psd_witness_8_obj : sumX 8 (vecX sosVec8) = 60 := by decide

def sosVec10 : List Int :=
  [22, 16, 14, 18, 14, 14, 16, 14, 16, 22, 12, 10, 12, 10, 12, 10, 12, 12, 20, 4, 10, 8, 4, 8, 8, 10, 12, 8, 4, 6, 8, 6, 8, 12, 8, 8, 6, 8, 12, 12, 6, 8, 6, 4, 12, 8, 4, 8, 10, 8, 8, 10, 4, 10, 12]

def sosFactors10 : List (Int × List Int) := [
  (3126138896710028430, [29, 22, 16, 14, 18, 14, 14, 16, 14, 16, 22]),
  (81198412901559180, [0, 77, -2, -9, -24, -9, 20, -31, 20, -2, 48]),
  (8531717297627595, [0, 0, 276, -144, 1, 10, -142, -34, 12, 45, -2]),
  (131388446383464963, [0, 0, 0, 60, -10, -31, -29, -5, -5, 10, 20]),
  (408369495516174885, [0, 0, 0, 0, 37, -8, -4, -28, -2, 13, -2]),
  (120878982392553, [0, 0, 0, 0, 0, 2027, -707, -435, -335, -1060, 960]),
  (29146447367380, [0, 0, 0, 0, 0, 0, 3069, -758, -3566, 576, 205]),
  (17515519956620, [0, 0, 0, 0, 0, 0, 0, 3373, -740, 765, -479]),
  (35822424861300, [0, 0, 0, 0, 0, 0, 0, 0, 2501, -3292, -765]),
  (805526927047766, [0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 223]),
  (62453308180940345746, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
]

private theorem sosVec10_lin : checkPrimalSA1 10 29 sosVec10 = true := by decide
private theorem sosVec10_psd : checkSOS 10 29 sosVec10 90658028004590824470 sosFactors10 = true := by decide

theorem psd_witness_10 : SA1PSDFeasible 10 29 (vecX sosVec10) (vecY 10 sosVec10) :=
  sos_psd_feasible sosVec10_lin sosVec10_psd

theorem psd_witness_10_obj : sumX 10 (vecX sosVec10) = 166 := by decide

/-! ### 3. Equality `SA_1^+(N) = SA_1(N)` for every `1 ≤ N ≤ 14` -/

/-- Exact `SA_1(N)` value `(num, den)` for `1 ≤ N ≤ 14`:
    `1, 2, 2, 3, 4, 4, 4, 60/13, 36/7, 166/29, 44/7, 48/7, 52/7, 8`. -/
def sa1ExactVal : Nat → Nat × Nat
  | 1  => (1, 1)
  | 2  => (2, 1)
  | 3  => (2, 1)
  | 4  => (3, 1)
  | 5  => (4, 1)
  | 6  => (4, 1)
  | 7  => (4, 1)
  | 8  => (60, 13)
  | 9  => (36, 7)
  | 10 => (166, 29)
  | 11 => (44, 7)
  | 12 => (48, 7)
  | 13 => (52, 7)
  | 14 => (8, 1)
  | n  => (4 * n, 7)

private theorem sa1_upper_1 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 1 D X Y) : sumX 1 X ≤ 1 * (D : Int) := by
  have h0 := h.hiS 0 (by omega)
  simp [sumX, sumRange]
  omega

private theorem sa1_upper_2 {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible 2 D X Y) : sumX 2 X ≤ 2 * (D : Int) := by
  have h0 := h.hiS 0 (by omega)
  have h1 := h.hiS 1 (by omega)
  simp [sumX, sumRange]
  omega

/-- Upper bound: every `SA_1`-feasible point on `1 ≤ N ≤ 14` satisfies the exact `SA_1(N)` ceiling. -/
theorem sa1_upper_le_14 {N D : Nat} (h1 : 1 ≤ N) (h14 : N ≤ 14)
    {X : Nat → Int} {Y : Nat → Nat → Int} (h : SA1Feasible N D X Y) :
    ((sa1ExactVal N).2 : Int) * sumX N X ≤ ((sa1ExactVal N).1 : Int) * (D : Int) := by
  match N, h1, h14, h with
  | 1, _, _, h  => simpa [sa1ExactVal] using sa1_upper_1 h
  | 2, _, _, h  => simpa [sa1ExactVal] using sa1_upper_2 h
  | 3, _, _, h  => simpa [sa1ExactVal] using sa1_upper_3 h
  | 4, _, _, h  => simpa [sa1ExactVal] using sa1_upper_4 h
  | 5, _, _, h  => simpa [sa1ExactVal] using sa1_upper_5 h
  | 6, _, _, h  => simpa [sa1ExactVal] using sa1_upper_6 h
  | 7, _, _, h  => have := sa1_upper_7 h; simp only [sa1ExactVal]; omega
  | 8, _, _, h  => simpa [sa1ExactVal] using sa1_upper_8 h
  | 9, _, _, h  => simpa [sa1ExactVal] using sa1_upper_9 h
  | 10, _, _, h => simpa [sa1ExactVal] using sa1_upper_10 h
  | 11, _, _, h => simpa [sa1ExactVal] using sa1_upper_11 h
  | 12, _, _, h => simpa [sa1ExactVal] using sa1_upper_12 h
  | 13, _, _, h => simpa [sa1ExactVal] using sa1_upper_13 h
  | 14, _, _, h => have := sa1_upper_14 h; simp only [sa1ExactVal]; omega

private def ind1 (i : Nat) : Bool := i == 0
private def ind2 (i : Nat) : Bool := i == 0 || i == 1
private def ind3 (i : Nat) : Bool := i == 0 || i == 1
private def ind4 (i : Nat) : Bool := i == 0 || i == 1 || i == 3
private def ind5 (i : Nat) : Bool := i == 0 || i == 1 || i == 3 || i == 4
private def ind6 (i : Nat) : Bool := i == 0 || i == 1 || i == 3 || i == 4

private theorem ind1_ok : is3APFreeBool 1 ind1 = true := by decide
private theorem ind2_ok : is3APFreeBool 2 ind2 = true := by decide
private theorem ind3_ok : is3APFreeBool 3 ind3 = true := by decide
private theorem ind4_ok : is3APFreeBool 4 ind4 = true := by decide
private theorem ind5_ok : is3APFreeBool 5 ind5 = true := by decide
private theorem ind6_ok : is3APFreeBool 6 ind6 = true := by decide

/-- Lower bound: for every `1 ≤ N ≤ 14`, there exists a `SA_1^+`-feasible point attaining `SA_1(N)`. -/
theorem psd_attains_sa1_le_14 {N : Nat} (h1 : 1 ≤ N) (h14 : N ≤ 14) :
    ∃ (D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int),
      SA1PSDFeasible N D X Y ∧
      ((sa1ExactVal N).2 : Int) * sumX N X = ((sa1ExactVal N).1 : Int) * (D : Int) := by
  match N, h1, h14 with
  | 1, _, _  => exact ⟨1, _, _, integral_psd_feasible ind1_ok, by decide⟩
  | 2, _, _  => exact ⟨1, _, _, integral_psd_feasible ind2_ok, by decide⟩
  | 3, _, _  => exact ⟨1, _, _, integral_psd_feasible ind3_ok, by decide⟩
  | 4, _, _  => exact ⟨1, _, _, integral_psd_feasible ind4_ok, by decide⟩
  | 5, _, _  => exact ⟨1, _, _, integral_psd_feasible ind5_ok, by decide⟩
  | 6, _, _  => exact ⟨1, _, _, integral_psd_feasible ind6_ok, by decide⟩
  | 7, _, _  =>
    exact ⟨2 * 7, _, _, mod_odd_psd_feasible (q := 7) (N := 7) (by omega) (by decide) (by omega),
      by simp [sa1ExactVal, sumX, sumRange_const]⟩
  | 8, _, _  =>
    exact ⟨13, vecX sosVec8, vecY 8 sosVec8, psd_witness_8,
      by rw [psd_witness_8_obj]; decide⟩
  | 9, _, _  =>
    exact ⟨2 * 7, _, _, mod_odd_psd_feasible (q := 7) (N := 9) (by omega) (by decide) (by omega),
      by simp [sa1ExactVal, sumX, sumRange_const]⟩
  | 10, _, _ =>
    exact ⟨29, vecX sosVec10, vecY 10 sosVec10, psd_witness_10,
      by rw [psd_witness_10_obj]; decide⟩
  | 11, _, _ =>
    exact ⟨2 * 7, _, _, mod_odd_psd_feasible (q := 7) (N := 11) (by omega) (by decide) (by omega),
      by simp [sa1ExactVal, sumX, sumRange_const]⟩
  | 12, _, _ =>
    exact ⟨2 * 7, _, _, mod_odd_psd_feasible (q := 7) (N := 12) (by omega) (by decide) (by omega),
      by simp [sa1ExactVal, sumX, sumRange_const]⟩
  | 13, _, _ =>
    exact ⟨2 * 7, _, _, mod_odd_psd_feasible (q := 7) (N := 13) (by omega) (by decide) (by omega),
      by simp [sa1ExactVal, sumX, sumRange_const]⟩
  | 14, _, _ =>
    exact ⟨2 * 7, _, _, mod_odd_psd_feasible (q := 7) (N := 14) (by omega) (by decide) (by omega),
      by simp [sa1ExactVal, sumX, sumRange_const]⟩

/-! ### 4. Strict separation `SA_1^+(N) < 4N/7 = SA_1(N)` for EVERY `N ≥ 15` -/

/-- Certified PSD base ceiling `(p_m, q_m)` for `m ∈ {15..21}`. -/
def psdBaseCeiling : Nat → Nat × Nat
  | 15 => (433, 51)
  | 16 => (307, 34)
  | 17 => (1331, 139)
  | 18 => (1480, 147)
  | 19 => (554816, 52325)
  | 20 => (23570, 2117)
  | _  => (756, 65)

/-- Explicit rational upper ceiling `(p, q)` strictly below `4N/7` for every `N ≥ 15`,
    obtained by splitting `N = m + 7 * t` with `m ∈ {15..21}` and using the certified
    PSD onset dual on `m` plus `t` copies of `SA_1(7) = 4`. -/
def psdStrictCeiling (N : Nat) : Nat × Nat :=
  let t := (N - 15) / 7
  let pair := psdBaseCeiling (15 + (N - 15) % 7)
  (pair.1 + 4 * t * pair.2, pair.2)

theorem psdStrictCeiling_pos (N : Nat) : 0 < (psdStrictCeiling N).2 := by
  unfold psdStrictCeiling
  have hmod : (N - 15) % 7 < 7 := Nat.mod_lt _ (by decide)
  match h : (N - 15) % 7 with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [psdBaseCeiling]
  | k + 7 => omega

/-- For every `N ≥ 15`, the certified PSD ceiling is strictly smaller than `4N/7`. -/
theorem psdStrictCeiling_lt_four_sevenths {N : Nat} (hN : 15 ≤ N) :
    7 * (psdStrictCeiling N).1 < 4 * N * (psdStrictCeiling N).2 := by
  unfold psdStrictCeiling
  have hdiv : N = (15 + (N - 15) % 7) + 7 * ((N - 15) / 7) := by omega
  have hmod : (N - 15) % 7 < 7 := Nat.mod_lt _ (by decide)
  generalize ht : (N - 15) / 7 = t at hdiv ⊢
  match hm : (N - 15) % 7 with
  | 0 => simp only [Nat.add_zero, psdBaseCeiling]; omega
  | 1 => simp only [Nat.reduceAdd, psdBaseCeiling]; omega
  | 2 => simp only [Nat.reduceAdd, psdBaseCeiling]; omega
  | 3 => simp only [Nat.reduceAdd, psdBaseCeiling]; omega
  | 4 => simp only [Nat.reduceAdd, psdBaseCeiling]; omega
  | 5 => simp only [Nat.reduceAdd, psdBaseCeiling]; omega
  | 6 => simp only [Nat.reduceAdd, psdBaseCeiling]; omega
  | k + 7 => omega

/-- Helper: adding a 7-site block adds at most `4 * D` to `sumX`. -/
private theorem psd_step_7 {M D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible (M + 7) D X Y) :
    sumX (M + 7) X ≤ sumX M X + 4 * (D : Int) := by
  have hR := sa1_upper_7 h.restrictRight.linear
  have hsplit : sumX (M + 7) X = sumX M X + sumX 7 (fun i => X (M + i)) := sumRange_add M 7 X
  omega

/-- Strong induction: for every `N ≥ 15`, every `SA_1^+`-feasible point satisfies the
    uniform strict rational ceiling `psdStrictCeiling N < 4N/7`. -/
theorem psd_strict_upper_ge_15 {N D : Nat} (hN : 15 ≤ N)
    {X : Nat → Int} {Y : Nat → Nat → Int} (h : SA1PSDFeasible N D X Y) :
    ((psdStrictCeiling N).2 : Int) * sumX N X ≤ ((psdStrictCeiling N).1 : Int) * (D : Int) := by
  have hmain : ∀ (t : Nat) (m : Nat) (hm : 15 ≤ m ∧ m ≤ 21)
      {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
      SA1PSDFeasible (m + 7 * t) D X Y →
      ((psdStrictCeiling (m + 7 * t)).2 : Int) * sumX (m + 7 * t) X ≤
      ((psdStrictCeiling (m + 7 * t)).1 : Int) * (D : Int) := by
    intro t
    induction t with
    | zero =>
      intro m hm D X Y h0
      have heq : m + 7 * 0 = m := by omega
      rw [heq] at h0 ⊢
      have hcases : m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [psdStrictCeiling, psdBaseCeiling] using psd_upper_15_center h0
      · simpa [psdStrictCeiling, psdBaseCeiling] using psd_upper_16 h0
      · simpa [psdStrictCeiling, psdBaseCeiling] using psd_upper_17 h0
      · simpa [psdStrictCeiling, psdBaseCeiling] using psd_upper_18 h0
      · simpa [psdStrictCeiling, psdBaseCeiling] using psd_upper_19 h0
      · simpa [psdStrictCeiling, psdBaseCeiling] using psd_upper_20 h0
      · simpa [psdStrictCeiling, psdBaseCeiling] using psd_upper_21 h0
    | succ t ih =>
      intro m hm D X Y hs
      have hrewrite : m + 7 * (t + 1) = (m + 7 * t) + 7 := by omega
      rw [hrewrite] at hs ⊢
      have hleft := ih m hm hs.restrictLeft
      have hstep := psd_step_7 hs
      have hceil_eq :
          (psdStrictCeiling ((m + 7 * t) + 7)).2 = (psdStrictCeiling (m + 7 * t)).2 ∧
          (psdStrictCeiling ((m + 7 * t) + 7)).1 =
            (psdStrictCeiling (m + 7 * t)).1 + 4 * (psdStrictCeiling (m + 7 * t)).2 := by
        unfold psdStrictCeiling
        have hm1 : ((m + 7 * t + 7) - 15) / 7 = ((m + 7 * t) - 15) / 7 + 1 := by omega
        have hm2 : ((m + 7 * t + 7) - 15) % 7 = ((m + 7 * t) - 15) % 7 := by omega
        rw [hm1, hm2]
        constructor
        · rfl
        · dsimp only
          have hmul : 4 * ((m + 7 * t - 15) / 7 + 1) * (psdBaseCeiling (15 + (m + 7 * t - 15) % 7)).2 =
              4 * ((m + 7 * t - 15) / 7) * (psdBaseCeiling (15 + (m + 7 * t - 15) % 7)).2 +
              4 * (psdBaseCeiling (15 + (m + 7 * t - 15) % 7)).2 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega
      rcases hceil_eq with ⟨hq_eq, hp_eq⟩
      rw [hq_eq, hp_eq]
      have hq_nn : (0 : Int) ≤ ((psdStrictCeiling (m + 7 * t)).2 : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hstep hq_nn
      rw [Int.mul_add] at hmul
      have hcast : (((psdStrictCeiling (m + 7 * t)).1 + 4 * (psdStrictCeiling (m + 7 * t)).2 : Nat) : Int) * (D : Int) =
          ((psdStrictCeiling (m + 7 * t)).1 : Int) * (D : Int) +
          ((psdStrictCeiling (m + 7 * t)).2 : Int) * (4 * (D : Int)) := by
        rw [Int.natCast_add, Int.natCast_mul, Int.add_mul]
        have h4 : ((4 : Nat) : Int) = 4 := rfl
        rw [h4]
        congr 1
        ac_rfl
      rw [hcast]
      omega
  have hdecomp : N = (15 + (N - 15) % 7) + 7 * ((N - 15) / 7) := by omega
  have hm : 15 ≤ 15 + (N - 15) % 7 ∧ 15 + (N - 15) % 7 ≤ 21 := by omega
  have h' : SA1PSDFeasible ((15 + (N - 15) % 7) + 7 * ((N - 15) / 7)) D X Y := hdecomp ▸ h
  have hres := hmain ((N - 15) / 7) (15 + (N - 15) % 7) hm h'
  exact hdecomp.symm ▸ hres

/-! ### 5. Exact 15-site lower witness (`25/3`) and limiting density `1/2` -/

/-- Lower half of the 15-site bracket: `SA_1^+(15) ≥ 25/3` (mod-9 repeated-residue PSD witness). -/
theorem psd_lower_15 :
    ∃ (D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int),
      SA1PSDFeasible 15 D X Y ∧ 3 * sumX 15 X = 25 * (D : Int) :=
  ⟨2 * 9, _, _, mod_odd_psd_feasible (q := 9) (N := 15) (by omega) (by decide) (by omega),
    by simp [sumX, sumRange_const]⟩

/-- Exact rational `ε`-`N` limiting density `1/2` for `SA_1^+(N) / N`:
    For every `k ≥ 1`, let `L = 2 * k` and `N₀ = max 7 (L * (L + 1))`.
    Then for EVERY `N ≥ N₀`:
    - Lower: there is a `SA_1^+`-feasible point with `sumX N X / (N * D) > 1/2`, i.e., `2 * sumX N X ≥ (N + 1) * D`.
    - Upper: every `SA_1^+`-feasible point satisfies `2 * k * sumX N X ≤ (k + 1) * N * D`,
      i.e., `sumX N X / (N * D) ≤ 1/2 + 1/(2k)`. -/
theorem psd_limiting_density_half (k : Nat) (hk : 1 ≤ k) :
    let L := 2 * k
    let N0 := max 7 (L * (L + 1))
    ∀ N, N0 ≤ N →
      (∃ (D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int),
        SA1PSDFeasible N D X Y ∧ 2 * sumX N X = ((N : Int) + 1) * (D : Int)) ∧
      (∀ {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
        SA1PSDFeasible N D X Y →
        2 * (k : Int) * sumX N X ≤ ((k : Int) + 1) * (N : Int) * (D : Int)) := by
  intro L N0 N hN
  have hN7 : 7 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
  have hNL : L * (L + 1) ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
  constructor
  · exact ⟨4 * N, _, _, uniform_psd_lower hN7, uniform_psd_lower_obj N⟩
  · intro D X Y h
    have hwin := psd_window_upper (N := N) (L := L) (by omega) (by dsimp [L]; omega) h
    have hprod_le : (N + L - 1) * (L + 1) ≤ N * (L + 2) := by
      have h1 : (N + L - 1) * (L + 1) ≤ (N + L) * (L + 1) :=
        Nat.mul_le_mul_right (L + 1) (by omega)
      have h2 : (N + L) * (L + 1) = N * (L + 1) + L * (L + 1) := Nat.add_mul N L (L + 1)
      have h3 : N * (L + 2) = N * (L + 1) + N := by
        rw [show L + 2 = (L + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    have hprod_le_int : ((N + L - 1 : Nat) : Int) * ((L : Int) + 1) ≤ (N : Int) * ((L : Int) + 2) := by
      have hcast := Int.ofNat_le.mpr hprod_le
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_add] at hcast
      exact hcast
    have hD_nn : (0 : Int) ≤ (D : Int) := by omega
    have hbound1 := Int.le_trans hwin (Int.mul_le_mul_of_nonneg_right hprod_le_int hD_nn)
    have hL_cast : (L : Int) = 2 * (k : Int) := by
      change ((2 * k : Nat) : Int) = 2 * (k : Int)
      rw [Int.natCast_mul]; rfl
    rw [hL_cast] at hbound1
    have hLHS : 2 * (2 * (k : Int)) * sumX N X = 2 * (2 * (k : Int) * sumX N X) := by ac_rfl
    have hRHS : (N : Int) * (2 * (k : Int) + 2) * (D : Int) =
        2 * (((k : Int) + 1) * (N : Int) * (D : Int)) := by
      have : 2 * (k : Int) + 2 = 2 * ((k : Int) + 1) := by omega
      rw [this]
      ac_rfl
    rw [hLHS, hRHS] at hbound1
    omega

/-! ### 6. Master Statement: Complete P1 Theorem 5.11 -/

/-- **P1 Theorem 5.11 (First PSD Separation).**
    1. For every `1 ≤ N ≤ 14`, `SA_1^+(N) = SA_1(N)` (both upper bound and PSD attainment).
    2. For every `N ≥ 15`, `SA_1^+(N) ≤ p/q < 4N/7 = SA_1(N)` with an explicit uniform rational ceiling.
    3. At `N = 15`, `25/3 ≤ SA_1^+(15) ≤ 433/51`.
    4. For every `N ≥ 7` and `L ≥ 1`, `(N + 1)/2 ≤ SA_1^+(N) ≤ (N + L - 1)(L + 1)/(2L)`.
    5. The limiting density `lim_{N → ∞} SA_1^+(N) / N` equals `1/2` (explicit `1/(2k)` rate). -/
theorem thm_5_11 :
    (∀ N : Nat, 1 ≤ N → N ≤ 14 →
      (∀ {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
        SA1Feasible N D X Y →
        ((sa1ExactVal N).2 : Int) * sumX N X ≤ ((sa1ExactVal N).1 : Int) * (D : Int)) ∧
      (∃ (D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int),
        SA1PSDFeasible N D X Y ∧
        ((sa1ExactVal N).2 : Int) * sumX N X = ((sa1ExactVal N).1 : Int) * (D : Int))) ∧
    (∀ N : Nat, 15 ≤ N →
      0 < (psdStrictCeiling N).2 ∧
      7 * (psdStrictCeiling N).1 < 4 * N * (psdStrictCeiling N).2 ∧
      (∀ {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
        SA1PSDFeasible N D X Y →
        ((psdStrictCeiling N).2 : Int) * sumX N X ≤ ((psdStrictCeiling N).1 : Int) * (D : Int))) ∧
    ((∃ (D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int),
        SA1PSDFeasible 15 D X Y ∧ 3 * sumX 15 X = 25 * (D : Int)) ∧
     (∀ {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
        SA1PSDFeasible 15 D X Y → 51 * sumX 15 X ≤ 433 * (D : Int))) ∧
    (∀ N L : Nat, 7 ≤ N → 1 ≤ L →
      (∃ (D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int),
        SA1PSDFeasible N D X Y ∧ 2 * sumX N X = ((N : Int) + 1) * (D : Int)) ∧
      (∀ {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
        SA1PSDFeasible N D X Y →
        2 * (L : Int) * sumX N X ≤ ((N + L - 1 : Nat) : Int) * ((L : Int) + 1) * (D : Int))) ∧
    (∀ k : Nat, 1 ≤ k →
      ∀ N : Nat, max 7 ((2 * k) * (2 * k + 1)) ≤ N →
        (∃ (D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int),
          SA1PSDFeasible N D X Y ∧ 2 * sumX N X = ((N : Int) + 1) * (D : Int)) ∧
        (∀ {D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int},
          SA1PSDFeasible N D X Y →
          2 * (k : Int) * sumX N X ≤ ((k : Int) + 1) * (N : Int) * (D : Int))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N h1 h14
    exact ⟨fun h => sa1_upper_le_14 h1 h14 h, psd_attains_sa1_le_14 h1 h14⟩
  · intro N h15
    exact ⟨psdStrictCeiling_pos N, psdStrictCeiling_lt_four_sevenths h15,
      fun h => psd_strict_upper_ge_15 h15 h⟩
  · exact ⟨psd_lower_15, fun h => psd_upper_15_center h⟩
  · intro N L hN hL
    exact ⟨⟨4 * N, _, _, uniform_psd_lower hN, uniform_psd_lower_obj N⟩,
      fun h => psd_window_upper (by omega) hL h⟩
  · intro k hk N hN
    exact psd_limiting_density_half k hk N hN

end PSDSeparation
