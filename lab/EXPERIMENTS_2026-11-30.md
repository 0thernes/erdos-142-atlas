# Experiments 2026-11-30 — synthesis

Four first experiments were run against the Google AI leads and the white-whale page's two portals. All code is in `lab/experiments_2026_11_30.py` and `lab/experiments_2026_11_30b.py`; raw data in `lab/out/experiments.json` and `experiments_b.json`.

---

## E1 — The opposite regime (`N` bounded by `k`): a clean theorem at the top

**Theorem (derived).** For `N ≥ 3` and `k ≥ ⌈(N+1)/2⌉`, `r_k(N) = N − 1`; for `k > N`, `r_k(N) = N`.

*Proof.* If `k > N`, no k-AP fits, so the whole interval works. If `k ≥ (N+1)/2`, every k-AP of difference `d ≥ 2` spans `(k−1)d+1 ≥ 2k−1 ≥ N`, so only `d = 1` (and, at equality, the single `d = 2, a = 1` AP) can occur. The `d = 1` intervals of length `k` are `[a, a+k−1]`, `a = 1..N−k+1`; their intersection is `[N−k+1, k]`, nonempty exactly when `k ≥ (N+1)/2`. Deleting the midpoint `⌈(N+1)/2⌉` (which lies in every interval, and in the single `d=2` AP at equality) destroys every k-AP; hence `r_k(N) = N−1`. ∎

The ILP table (E1) confirms the theorem for `N ≤ 20` and shows the hard boundary: at `k ≈ N/2`, the answer drops below `N−1` and the exact value depends on the arithmetic of the interval. **The white-whale page's "mod-2/mod-6 casework" is not visible at the top of the opposite regime**; if it exists, it is at the boundary `k ≈ N/2`, not in the `k ≥ N/2` half. The page's claim is therefore *not reproduced* in the range computed.

---

## E2 — Twin sets: the variant is trivial unless the sets are disjoint

As stated ("two rival sets", no disjointness), taking `A = B` gives `2 r_3(N)` whenever `A` is 3-AP-free, because a 3-AP-free set has no midpoint of two of its own elements. The ILP confirms `twin(N) = 2 r_3(N)` for all `N ≤ 24`.

**Disjoint twin sets** (the interesting version) are not free: at `N = 24`, `twin_disjoint = 16` while `2 r_3(24) = 20` (gap 4). The full table is in `lab/out/experiments_b.md`. The dump's variant #6 is therefore **under-specified**, and the disjoint version is a genuine (small) new extremal problem.

---

## E3 — LP + local windows: not tight; the Lasserre lift is needed

The "monster hybrid" first rung: the 3-AP LP plus sliding-window constraints `∑_{i∈I} x_i ≤ r_3(|I|)` for windows of length `L ≤ N−1` (the full interval excluded, to avoid the tautology).

- At `N = 30`, the all-local LP is **12.0 = r_3(30)** (tight), but the half-local LP (windows `L ≤ 15`) is 15.0 (gap +3).
- Across `N = 8..30`, the all-local LP is **not** always tight: gaps of +0.67 to +1.0 occur at many `N` (17, 18, 19, 21, 22, 23, 25, 27, 28, 29), while it is tight at 9, 11, 13, 14, 15, 16, 20, 24, 26, 30.

So **local window inequalities alone do not close the LP gap**; the SoS/Lasserre lift (or a genuinely different constraint family) is required. The dump's "lethal hybrid" is not lethal at level 1.

---

## E4 — The no-carry sphere scan: the asymptotic constant is not visible

The first scan used digits `0..m−1`; that is **invalid** as a Behrend construction because carries in `a+c=2b` can break the sphere argument. The valid scan uses digits `0..⌊m/2⌋−1` (no carries), fixed sum of squares, and exact digit DP.

- Effective `c = log(N/size) / √log N` at `N ≤ 10^15` ranges **≈ 2.14 to 2.46**.
- The minimum (`c ≈ 2.1445` at `m=24, d=6, N≈1.9×10^8`) is **below the EHPS asymptotic constant 2.219010**; the maximum at the largest `N` (`m=10, d=15, N=10^15`) is **2.458**, above it.
- The approach to 2.219 is **non-monotone**: the effective constant oscillates with `(d, m)` and is not yet at its asymptotic value even at `N = 10^15`.

This is a finite-size/ripple effect: it does not contradict the asymptotic constant (which is a limit, not a bound at finite `N`), but it shows that **the constant 2.219 is invisible at computational scales** — the "uncanny valley" between the exact small-N values (density ~0.2) and the asymptotic regime (density ~10^-6 at N=10^15). The ripple hypothesis (`ψ(√log N)`) remains untested at the scale where `d*` is large.

---

## E5 — The D=27 attempt

`beta_exact.exe 3 27` (Neon4 Rust) failed with *"memory allocation of 8,589,934,592 bytes failed"* under concurrent agent load; a second attempt failed identically. `D=27` needs ≥8 GB for a single array; the box was saturated. The exact `β_3(27)` remains open; the sandwich `2/7 ≤ β_3(27) ≤ 384/1321` stands.

---

## E6 — Entropy to N=60 (new exact values)

Neon4's Rust `entropy_sat` was run here for N=53..60:

| N | I₃(N) | log₂ I₃ / r₃ |
|---:|---:|---:|
| 53 | 1,736,651,155 | 1.8055 |
| 54 | 2,353,123,228 | 1.7296 |
| 55 | 3,183,508,708 | 1.7538 |
| 56 | 4,297,261,802 | 1.7778 |
| 57 | 5,786,237,222 | 1.8017 |
| 58 | 7,797,127,824 | 1.7295 |
| 59 | 10,479,056,060 | 1.7519 |
| 60 | 14,052,658,778 | 1.7742 |

The ratio still oscillates in `[1.73, 1.81]` with no trend to 1. **Log-concavity of the independence polynomial fails at N=58 and N=59** (index 18: `c₁₈² < c₁₇·c₁₉`); it holds for N≤56 and at N=60. Extremizer counts: 2 at N=58, 4 at N=59, 6 at N=60.

---

## E7 — Mixed-radix search (Google lead #3)

Types `(4,2),(6,3),(8,4),(10,5)`, `d ≤ 12`, exact digit DP. Best `c` per decade: 1.749 (10³), 2.032 (10⁶), 2.193 (10⁹, **below** EHPS 2.219), 2.236 (10¹⁰, **above**), 2.328 (10¹²). No asymptotic improvement; the finite-size crossing repeats.

---

## E8 — r₃(212) MILP (inconclusive)

HiGHS with all 3-AP constraints plus all window constraints (`N=212`), 600 s cap: dual bound 44, incumbent 37, gap ≈ 18.9 %. The MILP only re-derived the trivial upper bound `r₃(212) ≤ 44` and found a 37-set; it does not decide 43 vs 44. The exact value stays `{43, 44}`; a warm start from the known 43-witness plus Ergezer's witness-splitting/endpoint forcing is required.

---

## What changed in the atlas

- `HYPOTHESES.md` Q3 now carries the theorem and the corrected reading of the casework claim.
- `ATLAS.md` §2.5 records the theorem and the three experimental negatives (twin triviality, LP gap, no-carry scan).
- `FINDINGS` GA12–GA18 record the outcomes; the Google mine's `IDEAS.md`/`DIGEST.md` are updated with the results.
