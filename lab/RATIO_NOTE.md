# The r₃/r_j separation — a careful note (#4)

**Status · derived.** The 3–64 range depends on the Raghavan preprint. The [11 December 2026 extension](adjacent_windows/README.md) gives upper natural and upper logarithmic density one at a shrinking threshold. The fixed index remains unnamed. This page preserves the earlier product argument.

## Statement

For every fixed `m ≥ 65`, `r₃(N)/r_m(N) → 0` as `N → ∞`. Consequently, since
`r₃(N)/r₆₅(N) = ∏_{j=3}^{64} r_j(N)/r_{j+1}(N)` and `r_j ≥ r₃` for `j ≥ 3`,
some fixed `j ∈ {3, …, 64}` satisfies `liminf_{N→∞} r_j(N)/r_{j+1}(N) = 0`.

## Proof

1. **Upper bound for r₃ (Raghavan 2026).** `r₃(N) ≤ N exp(−c (log N / log log N)^{1/6})` for some `c>0` and all large `N`. Hence `log(r₃(N)/N) ≤ −c (log N/loglog N)^{1/6}`.
2. **Lower bound for r_m (Rankin/O'Bryant).** For `m ≥ 3`, `r_m(N) ≥ N exp(−C_m (log N)^{1/⌈log₂ m⌉})`. At `m=65`, `⌈log₂ 65⌉ = 7`, so `r₆₅(N) ≥ N exp(−C (log N)^{1/7})`.
3. **Ratio.** `log(r₃/r₆₅) ≤ −c(log N/loglog N)^{1/6} + C(log N)^{1/7} → −∞`, since `1/7 < 1/6` (the `loglog` denominator is lower order). Hence `r₃/r₆₅ → 0`.
4. For `m ≥ 65`, `r_m ≥ r₆₅`, so `r₃/r_m ≤ r₃/r₆₅ → 0`.
5. **Product.** If every `r_j/r_{j+1}` had `liminf > 0` for `j=3..64`, the product `r₃/r₆₅` would have `liminf > 0`, contradiction. So some fixed `j` has `liminf 0`.

**One index works at every threshold.** For each positive integer $t$, some index has upper natural density at least $1/62$ at threshold $1/t$. One index occurs for unboundedly many $t$. For any $\varepsilon>0$, choose such a $t$ with $1/t<\varepsilon$. Inclusion of the two level sets gives the same density lower bound at $\varepsilon$ for that single index. The argument gives existence, with no identification of the index.

## The crossover is astronomical

The sign of the exponent is eventually negative, but not at any scale one can compute. With `c = C = 1`, the exponent
`E(N) = −(log N/loglog N)^{1/6} + (log N)^{1/7}` is **positive** for `26 < N < exp(2.0995×10^9)` and only turns negative beyond `N ≈ exp(2.0995×10^9)`. At `N = 10^200` it is still `+0.347`. The reason is the `loglog` denominator: `(log N)^{1/6}/(log N)^{1/7} = (log N)^{1/42}` grows so slowly that the crossover sits at `log N ≈ 2.1×10^9`.

So the separation is a genuine asymptotic statement, but it is **not numerically witnessed** and cannot be checked against any table. It is exactly as strong as the two input bounds, and no stronger. `lab/ratio_separation.py` computes both roots and the samples.

## What it does and does not say

- It proves **liminf 0** for **some** adjacent pair, not a full limit for a named pair. Erdős's question — does `r_k/r_{k+1} → 0` for a fixed k? — remains open. A **positive upper-density** form was added on 2026-12-01 (Neon 4, `neon4-dossier/notes/RATIO_SEPARATION_NOTE.md`): for every `ε>0`, some fixed `j ∈ {3..64}` has upper density at least `1/62` in `{N : r_j(N)/r_{j+1}(N) ≤ ε}`. The argument is a pigeonhole on the product `r₃/r₆₅`; it still gives neither a full limit nor a name. With Kelley–Meka `1/12` the bounds are `1/4094` and `j ≤ 4096`.
- It depends on Raghavan (unrefereed). With Kelley–Meka (1/12) the threshold is `m ≥ 4097`; with Bloom–Sisask (1/9), `m ≥ 513`; with Raghavan (1/6), `m ≥ 65`. So the *shape* of the argument is folklore-in-spirit; the record threshold moves with the current exponent.
- It uses only published shapes, not constants.

## Verification

`lab/ratio_separation.py` checks the exponent arithmetic at `m = 65, 513, 4097` and evaluates the sign of `−c (log N/loglog N)^{1/6} + C (log N)^{1/7}` at sample `N` for representative constants.

## What would upgrade it

1. A full limit for a fixed `j` (would answer Erdős's ratio question).
2. A published input reaching the smaller range. The published 1/12 exponent gives `m ≥ 4097`. The `m ≥ 513` route here uses the separate Bloom–Sisask 1/9 preprint.
3. A constructive identification of the minimizing `j` along a subsequence (currently the pigeonhole gives no name).

**Ask Bloom/Raghavan:** is the `m=65` (Raghavan) form written anywhere? The `m=513`/4097 forms may be folklore; the `m=65` version is new only in the constant, not the idea.
