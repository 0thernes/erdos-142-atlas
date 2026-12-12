# Power lower bounds for progression saturation

[Five-page paper](Saturation.pdf) · [LaTeX source](Saturation.tex) · [Clean replay](verify.py)

**Item 20 · 11 December 2026 · Alexander Stephen Donahue.** This contribution to the collaborative Erdős #142 Atlas and Frontier Dossier is unrefereed. Priority and optimality are unverified. The work used OpenAI Codex agents for discovery, formalization and review.

Write $s_k(N)$ for the minimum cardinality of an inclusion-maximal subset of $\{0,\ldots,N-1\}$ free of nonconstant arithmetic progressions of length $k$. Put $m=|A|$ for any such set. The bounds are uniform over all interval lengths.

| Range | Lower exponent for $s_k(N)$ | Lean 4.35.0 integer bound | Theorem |
| --- | ---: | --- | --- |
| $k\ge4$ | $12/23\approx0.521739$ | $N^{12}\le 2^{55}m^{23}$ | [SlotBound.branching](Branch.lean) |
| $k=5$ | $10/19\approx0.526316$ | $N^{10}\le 3^{10}2^{24}m^{19}$ | [SlotBound.five](Five.lean) |
| $k\ge6$ | $4/7\approx0.571429$ | $N^4\le 3^4 2^9m^7$ | [SlotBound.sixSaturation](Six.lean) |

**Proof-checked.** Each row gives a fixed power gain over $\sqrt N$. The Lean proofs use list cardinalities and delete low-degree vertices before encoding the remaining progression witnesses. [PathBound.lean](PathBound.lean) defines maximality, proves the four-slot reduction and also gives the intermediate exponent $14/27$. [Compress.lean](Compress.lean) supplies the counting lemma for the stronger $12/23$ argument. [Center.lean](Center.lean) handles the middle of a five-term progression. The modules use only the Lean standard library and sit outside the repositories’ pre-existing theorem totals.

**Paper-only constants.** The entropy proof gives $N+m\le 2m^{23/12}$ for $k\ge4$, $N+2m\le2m^{7/4}+m^{19/10}$ for $k=5$, and $N+2m\le3m^{7/4}$ for $k\ge6$. These finite inequalities are stronger than the ones formalized above. Each member of $A$ counts once per class via a constant representation. The forbidden progressions always have positive step.

## Why the four-term projection matters

Every absent point completes a progression. Restrict to four consecutive positions containing it and reverse if necessary. A missing endpoint $x$ in $(x,y,z,t)$ gives $(a,b)=(y,t)$, so $a+b=2z$ and $3a-b=2x$. A missing interior point $x$ in $(y,x,z,t)$ gives $(a,b)=(y,-3z)$, so $a+b=-2t$ and $3a-b=6x$. In either class there are at most $m$ values of each of $a,b,a+b$. Choosing a single representation for each target makes $3a-b$ injective. The proof bounds this fourth projection using two descriptions of each of five linear forms.

[Katz and Tao](https://arxiv.org/abs/math/9906097) supply the shared-coordinate and path method. [Tao’s Theorem 1.3(i)](https://arxiv.org/abs/2511.15135) already implies a qualitative saving for the rational output slope $-1/3$. The goal here is an explicit exponent and a checked interval application. [Saengrungkongka](https://arxiv.org/abs/2609.02041) studies the related one-sided infinite covering problem. Internal missing positions also matter for finite maximality.

## Reproduce

From this directory with Python 3.9 or later and Lean 4.35.0 available, run the following commands.

```sh
python -B verify.py
python -B verify.py --lean
```

The first command checks the linear identities on a basis, tests the two-row decoding equations with exact fractions, and enumerates all maximal sets for $4\le k\le7$ and $1\le N\le13$. It finds 314, 156, 157 and 92 sets respectively. This finite check is a regression test. The second command also builds all six Lean modules in a temporary directory, treats warnings as errors and checks the listed theorem dependencies. To select a specific Lean executable use `--lean /path/to/lean`. Tectonic can typeset the paper with `tectonic Saturation.tex`.

**Open questions.** None of these arguments proves matching upper bounds or existence of a limiting exponent. The exact finite census ranges are unchanged. Erdős [problem #142](https://www.erdosproblems.com/142) asks for an asymptotic formula for the maximum $r_k(N)$ and remains open.
