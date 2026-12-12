# Joint defect profiles and persistent adjacent ratios for progression-free sets

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Paper (PDF)](Profiles.pdf) · [LaTeX](Profiles.tex) · [Verification transcript](verification.txt) · [Roadmap audit, items 8–28](ROADMAP.md) · [Content identifiers](SWHIDS.txt)

**Status on 12 December 2026** — AI-assisted preprint, unrefereed. The results concern the actual interval maxima. Erdős #142 remains open. No priority claim is made.

## What the arguments give

Write $r_k(n)$ for the largest size of a subset of $[1,n]$ with no nonconstant $k$-term arithmetic progression, $G_k(n)=\log(n/r_k(n))$, $s(n)=\log\log n$ and $q_j(n)=r_j(n)/r_{j+1}(n)$.

* **Common limits.** On one set of interval lengths, $\log(1+G_k(n))/s(n)$ converges for every fixed $k\ge3$. The set contains every integer from $Y^{1/H}$ to $Y$ for arbitrarily large $Y$ at each fixed $H\ge2$. One can start inside any other set with this property. The limits decrease weakly to zero. At a strict drop the corresponding adjacent ratio decays on this same set.
* **Frequency.** One fixed $3\le j\le4096$ works for every nonnegative radius $w(t)=o(t)$. For each such radius, take the centers $n\ge3$ for which $q_j(v)\le\exp(-(\log v)^{1/13})$ at **every** integer $v\ge3$ satisfying $|s(v)-s(n)|\le w(s(n))$. The set of these centers has upper double logarithmic density at least $7/26611$. This is the limsup of its weight through $Y$, with weights $1/(n\log n)$ and denominator $\log\log Y$. Theorem 2 gives an explicit extension to sufficiently small proportional radii. The center set can change with the radius.
* **Necessary behavior if no index works eventually.** For every $12/13<\gamma<1$ there are arbitrarily late intervals from $x$ to $\lfloor\exp((\log x)^{1/\gamma})\rfloor$ on which each length has at least two such small ratios. Their indices can vary. Some intermediate defect exponent must also oscillate by at least $1/(156\cdot4093)$ if none of the adjacent ratios tends to zero.

These are **derived** conclusions from the paper arguments and the cited Kelley–Meka and O’Bryant bounds. The earlier [power interval result](https://github.com/0thernes/erdos-142-atlas/tree/92e70f8f105c26e57f79adee521f7b745484581a/lab/adjacent_windows) concerned one ratio on a set of upper natural and logarithmic density one. Such sets can have zero upper double logarithmic density. The two new selection arguments can produce different indices. No numerical index or full asymptotic equivalent is known from this work.

The smaller range through 64 depends on Raghavan’s preprint. The infinite family of distinct indices depends on the quantitative all-length preprint of OpenAI. Neither preprint is needed for the range through 4096.

## Reproduction and scope

From this directory with Python 3.10 or newer, elan and the pinned Lean 4.35.0 toolchain available, run

```sh
python -B replay.py
tectonic Profiles.tex
```

The replay uses Python's standard library. It imports the earlier [Windows.lean](../adjacent_windows/Windows.lean). The standalone archive supplies that exact source in the sibling directory. The script compiles in an empty temporary directory with warnings treated as errors, checks the printed dependencies of the named declarations, runs the Lean kernel checker and requires rejection of a false strict inequality at equality.

| Source | Proof-checked scope |
| --- | --- |
| [Fusion.lean](Fusion.lean) | Refinement and countable diagonal selection |
| [Profile.lean](Profile.lean) | Joint dichotomy on integer scales for actual maxima and fixed ratios across countably many bands given endpoint inequalities |
| [Transition.lean](Transition.lean) | Two-label alternative on actual maxima given a strict cross-scale inequality |
| [Drift.lean](Drift.lean) | Ordered labels for nonnegative integer scores at staggered times |
| [Mass.lean](Mass.lean) | Finite double-coverage count and averaging over labels |

[tests.py](tests.py) exhausts subsets through 16 sites, tests synthetic density and integer score paths, and checks rational constants. These finite tests do not establish an asymptotic statement. The real-variable limits, change of variables, input estimates, counts, cutoffs and oscillation corollary are proved or cited in the manuscript and remain outside the Lean replay.

The Atlas collaboration and the earlier interval proof are credited in the paper. Codex assisted with research, writing, formalization and testing. The code and manuscript are distributed under Apache-2.0.
