# An explicit three-term coefficient · P9

[Paper](P9.pdf) · [LaTeX](P9.tex) · [Higher lengths and OpenAI family 159](HigherLengths.md) · [Replay output](checks.txt)

**Roadmap 24, 11 December 2026.** The P9 draft gives a candidate numerical version of [Raghavan's Theorem 1.4](https://arxiv.org/pdf/2603.27045v3#page=2). For every integer $n\ge16$, with natural logarithms,

$$
r_3(n)\le n\exp\left[-2^{-22}\left(\frac{\log n}{\log\log n}\right)^{1/6}\right].
$$

**Paper-only, unrefereed.** The numerical coefficient comes from the accompanying derivation. Raghavan supplies the scale and the repeated sifting method. The exponent and the asymptotic window are unchanged. At ordinary sizes the bound by disjoint triples is stronger. Erdős #142 remains open.

## What changed in the proof

1. **A finite error in S09.** With normalized convolution as in [Definition 2.1](https://arxiv.org/pdf/2603.27045v3#page=3), take $G=\mathbb Z/3$, $A=M=L=\{0\}$ and $S=\{1\}$. For $K=\eta=k=1$ and $\epsilon=1/2$, the positive size requirement in [Theorem 4.9](https://arxiv.org/pdf/2603.27045v3#page=19) forces $X=S$. The smoothed function at zero falls from one to zero. This contradicts the claimed uniform error bound. The objection concerns that auxiliary statement as written in v3.
2. **A repair.** [Schoen and Sisask, Theorem 5.1](https://arxiv.org/pdf/1408.2568#page=12) gives shifts in $qT-qT$. Keep the sampling set in its Bohr set and convolve with nine copies of its difference distribution. This gives multiplier $|\widehat{\mu_X}|^{18}$. A split at $1/2$ with phase tolerance $2^{-17}$ costs at most $2^{-9}$ after the energy bound. The proof includes the sampling and local spectrum estimates. Earlier, after moment transfer, it uses $h\circ h$ for nonnegative Fourier coefficients and controls the mixed terms at both signs.
3. **An explicit endpoint.** For group order $M=2n+1$, put $L=1+\log(M/r_3(n))$. The paper obtains $\log M\le2^{114} L^6\log(2L)$, then uses disjoint triples to absorb the shift from $L$ to $\log(n/r_3(n))$. The analytic steps still need independent review.
4. **A limit on the proposed transfer.** [O’Bryant's Rankin bound](https://arxiv.org/abs/0811.3057) rules out this scale for each fixed $k\ge65$, even with a positive coefficient depending on $k$. The question for $4\le k\le64$ is unresolved here. [HigherLengths.md](HigherLengths.md) distinguishes the 198-page paper, the Lean library and the separate comparator target.

## Reproduce the finite checks

Run these commands from this directory with Lean 4.35.0, Python 3.9 or later and Tectonic. The PDF build is optional for the tests.

```sh
lean -DwarningAsError=true AlmostPeriod.lean
lean -DwarningAsError=true Scale.lean
python -B verify.py
tectonic P9.tex
```

* [AlmostPeriod.lean](AlmostPeriod.lean) proves the singleton calculation, balanced identity, several integer budgets and the disjoint-triple count. [Scale.lean](Scale.lean) proves a dyadic arithmetic comparison, conditional on the displayed scale estimates when interpreted as defects. Eleven printed declarations use at most `propext` and `Quot.sound`.
* [verify.py](verify.py) checks 18 arithmetic and finite cases, including deliberately insufficient choices of the Fourier power and dyadic threshold. It does not estimate real logarithms by floating point. These tests do not verify the analytic theorem.
* To review the proof, check the uniformity of the gains under translation, the density costs through the last sift, the distinction between $X$ and its difference distribution, and the sum of log radius losses over all increments. A bounding constant cannot be read from the schematic curves in the teaching material.

## Provenance and coordination

Alexander Stephen Donahue, independent researcher. OpenAI Codex assisted with the derivation, source comparison and finite proofs for the collaborative Erdős #142 project. Priority unverified. The other research teams' interval relaxation, entropy and lower-bound work has separate authorship and evidence.

The six supplied materials identify P9 and the S09/S21/S22 terminology. The 28-item roadmap numbers this task **24**. The twenty Atlas zones have their own numbering. The source for S09 is v3, 15 May 2026, PDF SHA-256 `16831d9941682ed10e2f01ecb3b7448d213a32640e9a12fc2508ba6698337edc`. The [withdrawn S28 record](https://zenodo.org/records/24643030) is excluded. Removing the log-log loss by itself would leave the lower endpoint of the exponent window at $1/6$.

The source files are shared between the Atlas and the Frontier Dossier. The companion analytic paper is CC BY 4.0 and the code is Apache-2.0.
