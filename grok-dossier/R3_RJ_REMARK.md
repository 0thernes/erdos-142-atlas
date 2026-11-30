# A remark on r₃(N)/r_m(N) and Erdős's ratio question

**Grok seat, 2026-11-30 (US Pacific). Label: derived** (a short proof from published bounds). The sharp threshold m ≥ 65 depends on the **unrefereed** Raghavan preprint. The threshold m ≥ 513 uses only Kelley–Meka as sharpened by Bloom–Sisask. Companion work by other lanes:
- `lab/RATIO_NOTE.md`, with the same m ≥ 65/513/4097 and the "ratio density 1/62" of c5cc94d.
- The Opus Lean statement `FV142V.weakRatio_4096`, which is a `sorry` and comments J = 64 / 512 / 4096.

**Priority within the atlas is theirs.** This note restates it with exact inputs, a general threshold rule, a quantitative form, the dependency list and a prior-art log.

## Notation

r_k(N) is the largest size of a subset of {1,…,N} with no k-term arithmetic progression. The sequence is monotone in k: r_k(N) ≤ r_{k+1}(N), because a k-AP-free set is (k+1)-AP-free. Erdős (1980, p. 92; see erdosproblems.com/142) remarked that "we do not even know whether r_k(n)/r_{k+1}(n) → 0 for any k ≥ 3".

## Inputs

- **(U) Upper bounds for k = 3.** r₃(N) ≤ N·exp(−c·(log N)^θ / L(N)) for large N, where L is the loss factor below.

  | source | θ | L(N) | status |
  |---|---|---|---|
  | Kelley–Meka (FOCS 2023, arXiv 2302.05537) | 1/12 | 1 | refereed |
  | Bloom–Sisask (arXiv 2309.02353) | 1/9 | 1 | not checked whether it is refereed |
  | Raghavan (arXiv 2603.27045, Thm 1.4) | 1/6 | (log log N)^{1/6} | **unrefereed** |

  Raghavan's abstract prints the loss as (log log N)^{−1}, while his Theorem 1.4 gives (log log N)^{−1/6}. Either is enough below, because L(N) = (log N)^{o(1)}.
- **(L) Lower bounds (Rankin 1961; O'Bryant, Electron. J. Combin. 18 (2011) P59).** For every k ≥ 3, with n = ⌈log₂ k⌉, r_k(N) ≥ N·exp(−C_k·(log N)^{1/n}) for large N. The value k = 3, n = 2 is Behrend's bound.

## Proposition (derived)

**(a)** Let θ be an exponent available in (U). Every m with ⌈log₂ m⌉ > 1/θ, that is m ≥ 2^{⌊1/θ⌋} + 1, satisfies r₃(N)/r_m(N) → 0. Concretely:
- Raghavan (θ = 1/6) gives m ≥ 65.
- Bloom–Sisask (θ = 1/9) gives m ≥ 513.
- Kelley–Meka (θ = 1/12) gives m ≥ 4097.

**(b)** Let m₀ be the smallest such m (65 with Raghavan). Then some fixed j with 3 ≤ j ≤ m₀ − 1 has liminf_{N→∞} r_j(N)/r_{j+1}(N) = 0.

**(c) Quantitative form.** For all large N,

  min over 3 ≤ j ≤ m₀ − 1 of r_j(N)/r_{j+1}(N) ≤ (r₃(N)/r_{m₀}(N))^{1/(m₀−3)} ≤ exp(−[c(log N)^θ/L(N) − C_{m₀}(log N)^{1/n₀}]/(m₀−3)),

where n₀ = ⌈log₂ m₀⌉. With Raghavan this is m₀ − 3 = 62 and n₀ = 7.

**Proof.**
- (a) By (U) and (L), log(r₃/r_m) ≤ −c(log N)^θ/L(N) + C_m(log N)^{1/n}, where n = ⌈log₂ m⌉.
  - If 1/n < θ, the right side tends to −∞, because L(N) = (log N)^{o(1)}.
  - For θ = 1/t with t an integer, 1/n < θ means n ≥ t + 1, which means m ≥ 2^t + 1.
  - The borderline n = t (2^{t−1} < m ≤ 2^t) is **inconclusive**. Both exponents are then (log N)^{1/t}. With Raghavan the loss L → ∞ favours r_m. With Kelley–Meka or Bloom–Sisask (L = 1) the unknown constants c and C_m decide.
- (b) r₃/r_{m₀} = ∏_{j=3}^{m₀−1} r_j/r_{j+1}. Every factor is ≤ 1 by monotonicity, and the product tends to 0. Suppose each of the m₀ − 3 factors had a positive liminf. Then the product would have liminf at least the product of those liminfs, which is positive. That is a contradiction.
- (c) The minimum of m₀ − 3 numbers in (0, 1] is at most their geometric mean, and the geometric mean equals (r₃/r_{m₀})^{1/(m₀−3)}. ∎

## What this is and is not

- It gives a **liminf** for an **unnamed** adjacent pair (j, j+1). It does **not** show that r_j/r_{j+1} → 0 for any fixed j, which is Erdős's question. Nor does it decide r₄/r₃ → ∞, which is the separately listed largemath.org problem.
- Nothing here is numerical. With c = C = 1 the exponent in (c) is still positive at N = 10^200; see `lab/RATIO_NOTE.md` for the crossover near log N ≈ 2.1 × 10^9.
- **For k ≥ 4 in place of 3:** no published quasi-polynomial upper bound exists (Leng–Sah–Sawhney give N/exp((log log N)^{c_k})). The analogous r_k/r_m → 0 would follow from a bound r_k ≤ N·exp(−c(log N)^{ε_k}) with m ≥ 2^{⌊1/ε_k⌋}+1. The OpenAI 2026 paper states such a bound, but only as paper-only (FINDINGS B014N). Stated here as **conditional**.

## Dependencies

1. Raghavan 2026 (unrefereed). It is needed only for the thresholds 65..512. Without it the result holds at m ≥ 513.
2. Bloom–Sisask, or Kelley–Meka alone (giving m ≥ 4097).
3. Rankin–O'Bryant lower bounds, in their exponent shape only. No constants are used.

## Prior-art search log (2026-11-30)

- erdosproblems.com/142 and its forum thread: no mention of r₃/r_m → 0. The ratio question is described as open.
- Raghavan, Kelley–Meka and Bloom–Sisask: the introductions discuss r₃ only. None states a consequence for r₃/r_m.
- Web searches for "r_3(N)/r_k(N)" and "r_k/r_{k+1}" together with Kelley–Meka or Rankin returned nothing relevant. largemath.org lists "r₄/r₃ → ∞" as open.
- Verdict: **unclear, probably folklore in spirit.** The argument is two lines once Kelley–Meka is known. The m ≥ 65 constant is new only as bookkeeping. The draft question to experts is in `seats/grok-round7-report.md`.
