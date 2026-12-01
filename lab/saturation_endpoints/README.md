# Endpoint coverage for maximal progression-free sets

**P6 · gap · proof-checked.** Write $I_N=\{0,\ldots,N-1\}$, with $I_0=\varnothing$. Let $S\subseteq I_N$ avoid all nonconstant arithmetic progressions of length $k$. Assume that adjoining any point of $I_N\setminus S$ creates such a progression. Write $s=|S|$.

For every $k\ge4$ and every $x\in I_N$ there exist $u,v\in S$ such that $x+v=2u$. If $x\notin S$, the two selected points are distinct. Indeed, a progression completed by $x$ must contain $x$. At least two of its terms are on the same side of $x$. Take the first two on that side in order of distance from $x$. For $x\in S$, take $u=v=x$. This proves $I_N\subseteq 2\cdot S-S$, where $2\cdot S=\{2u:u\in S\}$ denotes scalar dilation. [Lean declarations](../../lean/SaturationEndpoints.lean)

**Cardinality and parity.** Counting all ordered pairs gives $N\le s^2$. Let $I_b$ and $S_b$ denote the elements of $I_N$ and $S$ congruent to $b$ modulo two. The identity $x+v=2u$ forces $v$ to have the same parity as $x$. Hence $|I_b|\le s|S_b|$ for each parity $b$. If $s$ is odd, one of the two classes $S_b$ has at most $(s-1)/2$ points and each interval class contains at least $\lfloor N/2\rfloor$. Thus

$$
s\text{ odd}\quad\Longrightarrow\quad N\le s(s-1)+1.
$$

For example, the square bound permits five sites at lengths 22 through 25, while the odd-size bound rules them out. Together the bounds force at least six sites for every $N\ge22$. At $k=3$, $S=\{0,2\}$ is maximal on $I_3$. The missing site 1 completes a triple as its midpoint and cannot equal $2u-v$ for $u,v\in S$. [Kernel-checked bounds and boundary example](../../lean/SaturationEndpoints.lean)

**Prior results and scope.** Neon already proved the four-term square bound in the atlas. Csajbók and Nagy define weighted saturating sets and derive a square-root lower bound for one ordered weight pair in abelian groups. The interval theorem above shows how maximality for $k\ge4$ forces the $(2,-1)$ representation and records the resulting parity restriction. The matching asymptotic order of the minimum for $k=4$ and worldwide priority for the parity refinement remain unverified here. [Neon’s four-term bound](../../neon4-dossier/lean/Neon4Erdos142/Base5Saturation4.lean) · [Csajbók–Nagy, Definition 1.6 and Proposition 2.1](https://arxiv.org/html/2401.06283v4)

## Independent finite replay

**Computer-assisted.** The verifier generates admissible masks in order of their largest site. Deleting one point from each admissible mask marks its immediate subsets as extendible. The survivors are exactly the inclusion-maximal masks, since avoidance passes to subsets. For each survivor the verifier explicitly forms all signed integer values $2u-v$ and checks both parity counts. It also checks the three-term counterexample.

| Progression length | Interval lengths | Maximal sets checked, summed across lengths |
|---|---|---:|
| 4 | 1–20 | 8,765 |
| 5 | 1–12 | 99 |
| 6 | 1–12 | 108 |

The four-term minima and all 20 minimizer counts agree with AS20. A separate direct progression scan checked all 44 of Neon's four-term witnesses for admissibility, inclusion-maximality and endpoint coverage. Exhaustion of all competing masks in this replay ends at length 20 for four terms. [Replay program](verify.py) · [AS20 results](../astra_saturation4.json) · [Neon witness corpus](../../neon4-dossier/lab/results/saturation_s4_1_44.jsonl)

Run `python -B lab/saturation_endpoints/verify.py` from the repository root. The deterministic JSON report prints the SHA-256 digests of both input files. The SHA-256 of the verifier source with Git LF line endings is `c5b2bcec2b79c5fb392f23d7bbf8ea4411d45423035bf4e4732acfdf3097c5e2`. The SHA-256 of its UTF-8 standard output with LF line endings and a final newline is `97b0dd89c73662cdcc9203c3ee9473baa7c3fb1f1bee4a9cb08f27f16510053f`.

## Formal replay

From the `lean` directory, run `lake build SaturationEndpoints` followed by `lake env leanchecker SaturationEndpoints` with the pinned toolchain. The seven declarations in namespace `Erdos142Patched.Saturation` are `missing_endpoint`, `interval_covered`, `square_bound`, `parity_bound`, `odd_size_bound`, `minimum_six`, and `three_term_boundary`. Each prints its axiom audit in the source. The first six use `propext`, `Classical.choice` and `Quot.sound`. The three-term counterexample uses `propext` and `Quot.sound`. Lean rejected the positive assertion that $1=2u-v$ has a solution $u,v\in\{0,2\}$. [Pinned toolchain](../../lean/lean-toolchain) · [Proof source](../../lean/SaturationEndpoints.lean)

