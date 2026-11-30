# β₃(D) decay and its link to r₃(N): Grok seat, round 7 item 3

**Labels:** the theorems are *derived* (proofs below); the numbers are *computer-assisted* (`python -B grok-dossier/beta_decay_grok.py`, standard library, output in `beta_decay_grok.json`). Companion notes by other lanes:
- `lab/BETA_DECAY.md`: the descriptive table and all-D fits.
- Opus C2 Theorem A: the same sandwich, proved independently.
- My earlier R26.

This note adds a finite certificate inequality, the asymptotic exclusion of power laws, and plateau-only fits.

Data: exact β₃(D) for D = 1..38 from `grok-dossier/beta_ladder/ladder.json`, which has max scores M_D, plus β₃(39..51) = 3/13 from Astra. I did not re-certify D ≥ 39; my own independent upper bound there is 29/125.

## Theorems (derived)

Let f_D(n) be the most ones in a length-n 0/1 word with no x_a = x_{a+d} = x_{a+2d} = 1 for 1 ≤ d ≤ D. Then β₃(D) = lim f_D(n)/n = inf_n f_D(n)/n by subadditivity.

**T1 (sandwich).** For every D ≥ 1:

  max_{n ≥ 1} r₃(n)/(n + D) ≤ β₃(D) ≤ min_{m ≤ 2D+1} r₃(m)/m.

*Proof of the lower bound.* Take an optimal A ⊆ [n] and repeat the block "indicator of A followed by D zeros" with period n + D. Two ones in different blocks are at distance at least D + 1. In a progression a, a+d, a+2d with d ≤ D, consecutive terms are at distance d ≤ D, so all three lie in one block, and hence in A. That is impossible. The density is r₃(n)/(n + D).

*Proof of the upper bound.* Every window of length m ≤ 2D + 1 of a legal word is 3-AP-free, because a progression inside it has step at most (m−1)/2 ≤ D. So it holds at most r₃(m) ones. Averaging over a tiling by such windows gives the bound. ∎

**T2 (finite certificate).** If the strict-prefix exploration for p/q at cutoff D terminates with max score M_D, then for every n ≥ 1:

  r₃(n) ≤ f_D(n) ≤ ⌊(p·n + M_D)/q⌋.

*Proof.* A 3-AP-free set in [n] is a legal word for every D, so r₃(n) ≤ f_D(n). Every legal word w has score q·ones(w) − p·|w| ≤ M_D. To see this, strip its shortest nonpositive prefixes; this leaves a word of the positive language, whose score is at most M_D. ∎

**T3 (no power law).** As D → ∞, β₃(D) = D^{−o(1)}. More precisely:
- β₃(D) ≥ r₃(D)/(2D) ≥ ½ exp(−C √log D) by T1 with n = D and Behrend (EHPS constant).
- β₃(D) ≤ r₃(2D+1)/(2D+1) ≤ exp(−c (log D)^{1/6−o(1)}) by Raghavan 2026 (unrefereed), or exp(−c (log D)^{1/9}) by Bloom–Sisask.

So log(1/β₃(D)) lies between c(log D)^{1/9} and C√log D + log 2 for large D. Any fit of the form β ≈ a·D^{−α} with α > 0 is **asymptotically false**, whatever its R² on the data. ∎

## Numbers

- **T1 on the data.** The sandwich holds for all 51 cutoffs (asserted in the script). The lower side is tight for 3 cutoffs and the upper side for 2. At D = 51 it reads 32/173 ≤ 3/13 ≤ 27/103.
- **T2 on the data.** Take the minimum over the 38 certified (p/q, M_D) pairs. This reproduces r₃(n) **exactly** for 29 values of n ≤ 44 (OEIS A003002), the largest being n = 44. It is never exact for n ≥ 45. At n = 211 it gives 59, while r₃(211) = 43. So T2 is a correct finite bound but weak past n ≈ 45. It does not improve r₃(212) ∈ {43, 44}.
- **Plateau-only fits.** Only 13 distinct drop points carry information in D = 3..51. Fitting all 50 cutoffs, as the lab note does, counts each plateau repeatedly. The fits below use G = log(1/β) = c·φ(D) + b at the 13 drop points:

  | φ(D) | c | b | RSS |
  |---|---|---|---|
  | √log D (Behrend shape) | 0.8147 | −0.1807 | 0.02917 |
  | log D (power law, excluded by T3) | 0.2703 | 0.4125 | 0.02584 |
  | (log D)^{1/6} | 3.1426 | −2.5405 | 0.03662 |
  | log log D | 0.5898 | 0.5865 | 0.04190 |
  | (log D)^g, best g | g = 0.93 | | 0.02576 |

  **Reading.** The data mildly prefer an exponent near 1 (power-law-like), and T3 rules that out asymptotically. The four shapes differ by less than a factor of 1.7 in RSS on 13 points with two parameters each, which is not significant. The ladder (D ≤ 51) cannot measure the decay exponent. Pre-asymptotic behaviour dominates. This is the honest conclusion, and it agrees with `lab/BETA_DECAY.md`.

## Gaps

- No rigorous lower bound on log(1/β₃(D)) at finite D better than T1 combined with A003002.
- T2 gives only certificates of the form p·n + M. A sharper finite r₃ bound would need certificates for the finite language (bounded length) instead of the asymptotic one.
