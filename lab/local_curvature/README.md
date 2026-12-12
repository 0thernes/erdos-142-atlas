# Local curvature of progression-free rank sequences

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Paper](Curvature.pdf) · [LaTeX](Curvature.tex) · [Proof report](verification.json) · [Exact tests](tests.txt) · [Findings](FINDINGS.tsv)

An unrefereed contribution to angle 22 of the Erdős #142 roadmap. The problem of obtaining the asymptotic formula for the maximal size of a progression-free set remains open here. The present result concerns sizes far below the maximum.

## Main estimate

Let a simple hypergraph have $M>0$ edges of size $h\ge3$ on $n$ vertices. Let $\Delta$ bound its maximum pair codegree. Write $t_j$ for the number of independent $j$-sets and $p_j=t_j/\binom nj$. For $k\ge h-2$ and $\beta=\Delta k^2/n\le1/16$, the manuscript proves

$$
1-\frac{p_k p_{k+2}}{p_{k+1}^2}
= \frac{h(h-1)M\, k(k-1)\cdots(k-h+3)}{n^h}(1+e_k),
\qquad |e_k|\le 7\beta.
$$

The product has $h-2$ factors. The relative error is uniform in the edge size. In particular the normalized row is strictly log-concave in this range. The paper also bounds the relative error in approximating $-\log p_m$ by the expected number of edges in a uniformly chosen $m$-set by $10\Delta(m-2)^2/n$ when $m\ge h$ and $16\Delta(m-2)^2\le n$.

For triples in an interval, the leading local term is asymptotic to $3k/(2n)$. The earlier [interval study](https://github.com/0thernes/erdos-142-atlas/tree/025b304a331b9536d5853cf80869acffe5d1a222/lab/interval_shape) proves the sign alone on a wider initial range for triples. The [adjacent-coefficient paper](https://github.com/0thernes/erdos-142-atlas/tree/31155407f811e31a2865bbcb1439e0d99ba55e93/lab/adjacent_coefficients) studies the interior and larger strides under a logarithmic density restriction. Neither universal unimodality for triples nor infinitude of negative minors is claimed here.

## Exact terminal coefficients for a growing progression length

For prime $p\ge7$ and $n=p(p-1)-1$, the largest subset avoiding $p$-term progressions has size $r=(p-1)^2$ and is unique. The paper classifies all $r-1$ sets by their complements. They consist of the multiples of $p$ with one extra point, or a full nonzero residue class modulo $p$. Hence $t_{r-1}=p(p-1)$. This concerns growing $p$. It leaves the fixed-length asymptotic problem open. [Independent enumeration](diagonal.py) agrees with the complete predicted families at $p=7,11,13$ in [these results](diagonal.txt).

## What Lean checks

| Module | Checked content |
|---|---|
| [Extension](Extension.lean) | Reused extension count and positive-step triple definition |
| [Census](Census.lean) | Kernel evaluation of two complement enumerations from the interval and progression lengths, including both signed comparisons |
| [BlockRigidity](BlockRigidity.lean) and [MixedRigidity](MixedRigidity.lean) | Two rigidity implications from explicit residue and offset hypotheses. Derivation of these hypotheses and the final family classification are written proofs. |
| [Pairs](Pairs.lean) | Ordered conflict decomposition, weighted incidence count and second moment, including the actual triple family |
| [Covariance](Covariance.lean) | Finite reversible-chain covariance estimate under contraction |
| [Envelope](Envelope.lean) | Relative error and strict sign from explicit real inequalities and the moment identity |

The combinatorial bounds supplying the hypotheses, coupling, integrated estimate and general AP specialization are written proofs. No end-to-end formalization of the main theorem is claimed. The Python tests independently count small examples and verify the logarithmic estimate with rational enclosures. They also enumerate hitting complements. At $h=11,n=43$ the last three counts are $3615,60,1$ with ordinary minor $-15$.

## Replay

Use Python 3.10+, Lean 4.35.0 on PATH and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) at the pinned revision, with dependency objects. Run from this directory.

~~~sh
python -B tests.py
python -B diagonal.py
python -B verify.py --mathlib /path/to/mathlib4
tectonic Curvature.tex
~~~

The verifier compiles fresh copies in a temporary directory, checks printed dependencies, replays each project module with leanchecker and compares the exact test transcript. The tarball for manuscript submission needs only the TeX file. Rebuilding a PDF may change its bytes.

## Provenance

[SHA-256 digests](SHA256SUMS) and [intrinsic content identifiers](SWHIDS.txt) identify the distributed files. A computed identifier does not certify archival ingestion or date. OpenAI Codex assisted with discovery, formalization, checks and drafting. No priority or peer-review claim is made. Original code is available under MIT or Apache-2.0, original prose under CC BY 4.0. See [license](LICENSE).
