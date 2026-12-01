# Myths — Erdős #142

Twenty misreadings, each with the correction and the source. This file is the antidote to the telephone game.

---

## M01 — "The three-term frontier is 1/9."

**Correction.** Raghavan 2026 gives `exp(−c(log N/log log N)^{1/6})`; the exponent is 1/6, not 1/9. The 1/9 of Bloom–Sisask 2023 is superseded for k=3.
**Source.** `FRONTIER.md`; arXiv 2603.27045v3; arXiv 2309.02353.

## M02 — "The shape is pinned down."

**Correction.** The bounds leave the window `[1/6,1/2]` for the defect exponent; even the exponent limit may fail. "Shape" is too strong; say "window".
**Source.** `FRONTIER.md`; `ATLAS.md` §1.

## M03 — "AI solved Erdős #142."

**Correction.** OpenAI 2026 is about #3 (reciprocal sums) and the quasipolynomial bound; #142 (the asymptotic formula) is open. The Lean proves a weaker bound than the paper.
**Source.** `erdosproblems.com/3`; `erdosproblemaday/day/3`; `FRONTIER.md`.

## M04 — "The OpenAI paper proves `(log N)^{ε}` in Lean."

**Correction.** The Lean proves `exp(−c(log log N)^{1+η})`; the `(log N)^{ε}` bound is paper-only.
**Source.** `lean/docs/159.md`; `FRONTIER.md`.

## M05 — "Behrend is `N^{1-o(1)}`, so the density is almost 1."

**Correction.** `N^{1-o(1)}` is a *size*, not a density. The density is `exp(−c√log N)`, which is small; at N=211 the exact density is 0.204, the Behrend formula ~0.006.
**Source.** `ATLAS.md` §1; `lab/out/summary.md`.

## M06 — "`r_3(N) ~ N/log N` is known."

**Correction.** It is not known. The upper bound is `N exp(−c(log N/log log N)^{1/6})`; the lower bound is `N exp(−C√log N)`. The `N/log N` is a threshold, not an asymptotic.
**Source.** `BOUND_ZOO.csv`; `FRONTIER.md`.

## M07 — "The reciprocal-sum conjecture is equivalent to `r_k = o(N/log N)`."

**Correction.** The reciprocal-sum condition needs summability of `r_k(2^j)/2^j`; a pointwise `o(N/log N)` is not enough (the harmonic sum `1/(j log j)` diverges). The sufficient bound is `N/((log N)(log log N)^2)`.
**Source.** `erdosproblems.com/3`; `RESEARCH_ROUTES.md` §5.

## M08 — "Szemerédi's theorem gives the bounds."

**Correction.** Szemerédi gives the qualitative `o(N)`; the quantitative bounds are the problem. The theorem is not effective in the needed form.
**Source.** `erdosproblems.com/139`; `ATLAS.md` §4.

## M09 — "The primes are AP-free."

**Correction.** The primes contain arbitrarily long APs (Green–Tao 2008); they are denser than Behrend sets but AP-rich relative to their density.
**Source.** Green–Tao 2008; `erdosproblems.com/219`.

## M10 — "The cap set problem is solved."

**Correction.** The finite-field cap set has upper `2.756^n` and lower `2.2^n`; the exact base is open. The integer AP problem is different (carries).
**Source.** Ellenberg–Gijswijt 2016; `PORTALS.csv`.

## M11 — "The random heuristic gives the truth."

**Correction.** The random subset heuristic gives density `N^{−2/k}`, off by `exp(c√log N)`; the extremal sets are structured, not random.
**Source.** `ATLAS.md` §9; `FINDINGS.tsv` M04.

## M12 — "Behrend is proven optimal."

**Correction.** It is a conjecture/folklore belief (Kalai 2024: "common belief is 1/2"); the upper bound is 1/6, not 1/2. Behrend is the best known construction, not a theorem.
**Source.** Kalai 2024; `ATLAS.md` §5.

## M13 — "The KM bound is tight."

**Correction.** KM is an upper bound; the lower bound is much smaller. The truth is between 1/6 and 1/2 in the defect exponent.
**Source.** `BOUND_ZOO.csv`.

## M14 — "The exponent is 1/9."

**Correction.** 1/9 is the Bloom–Sisask 2023 exponent; Raghavan 2026 gives 1/6. The 1/9 is a dated snapshot.
**Source.** `FRONTIER.md`.

## M15 — "2.667 is the truth."

**Correction.** 2.667 (base 2; 2.220039 in natural logs) was the best known construction constant (EHPS 2024), not the optimal constant. It is no longer the best: 555tery's kernel-checked construction gives 2.665 (natural 2.219010), and the Elsholtz–Roth preprint arXiv:2611.40206v1 (reported, unrefereed) gives below 2.60685 (natural below 2.17035). The true constant is unknown. *Updated 2026-12-01.*
**Source.** `ATLAS.md` §5.2.

## M16 — "The problem is independent of ZFC."

**Correction.** No evidence. It is a `Π^0_2` arithmetic statement; independence is a speculation, not a result.
**Source.** `FINDINGS.tsv` S/B rows; `ATLAS.md` §11.

## M17 — "`r_3(212)=43` is proven."

**Correction.** It is in `{43,44}`. A 43-witness exists; no 44-set has been found; the 44-set is not excluded. Ergezer calls the result "supporting, not proving".
**Source.** arXiv 2606.04016; `BOUND_ZOO.csv` B017.

## M18 — "The exact values are the asymptotic."

**Correction.** The exact values at N≤211 are in a dense pre-asymptotic regime; the asymptotic constructions are sparse. The data cannot discriminate the exponent.
**Source.** `lab/out/summary.md`; `ATLAS.md` §1.

## M19 — "The problem is unattackable."

**Correction.** That is Erdős's 1980 quote, not a theorem. The 2026 progress (1/12 → 1/9 → 1/6, the D-flow, the entropy bridge, the AI proofs) shows it is attackable, if not solved.
**Source.** erdosproblems.com/142; `ATLAS.md` §4.

## M20 — "The order of magnitude is unknown."

**Status: TRUE.** No function `f` with `r_k(N) ≍ f(N)` is known for any `k ≥ 3`; the coarse `N^{1-o(1)}` (Behrend) is not an order of magnitude, and the fine log-power is open. Erdős asked for the order of magnitude [Er80, Va99]; erdosproblems.com/142 calls a formula "far out of reach".
**Source.** `BOUND_ZOO.csv` B042 (unknown for any k); erdosproblems.com/142 (fetched 2026-11-30); Grok E06.

---

## The meta-myth

**"A dossier is a solution."** It is not. The atlas maps the absence; the solution is still open. The value is the map, the dedupe, the programs, and the honesty about the gaps.
