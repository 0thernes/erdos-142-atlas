# Sharp distribution bounds for progression-free sets as the forbidden length grows

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes) · 12 December 2026 · Study v1.0.0

[Paper](PrimeWindows.pdf) · [LaTeX](PrimeWindows.tex) · [Standalone Lean proof](PrimeWindows.lean) · [Replay](replay.txt) · [Dependency reports](axioms.txt) · [Exact tests](check.py) · [Test data](check.json) · [Content identifiers](IDENTIFIERS.md)

Choose a largest subset $A$ of $[0,n)$ with no nonconstant $k$-term arithmetic progression. Partition the interval into at most $H$ nonempty arithmetic progressions. Let $u_i$ be the fraction of the interval in cell $i$ and $v_i$ the fraction of $A$ there. How much can the two distributions differ?

**Derived · problem.** Uniformly over all lengths, all extremizers and all permitted partitions, the worst total variation distance and the worst Pearson divergence are both asymptotic to $1/k$ when $2\le H=o(k)$. Both tend to zero if $\log H=o(k\log k)$. The forbidden length grows in both statements. [Erdős #142](https://www.erdosproblems.com/142) remains open for fixed $k$.

**What changed.** The earlier [uniform variation study](../uniform_variation/README.md) reached the sharp total variation constant for $H=o(\sqrt{k})$ and vanishing total variation in the logarithmic range. This proof extends the sharp range to all sublinear budgets. It also controls the second moment $\sum_i v_i^2/u_i$, which weights short cells heavily. It uses one prime and the maximum of a signed counting error. The [two-prime density comparison](../scale_growth/README.md) treats fixed dilations. The present sharp density estimate allows dilations as large as $o(k)$.

## Finite statements

For any prime $3\le p\le k$ write $b=p-1$ and $\gamma=p/b$. Take any nonnegative integer $q$. Each row is **proof-checked · gap** in integer form, with the displayed division explained in the paper.

| Claim | Bound or witness | Lean declaration |
|---|---|---|
| All integer lengths $x\ge0$, $n\ge1$ | $r_k(x)/r_k(n)\le\gamma^q x/n+b^{-q-1}$ | `comparison` |
| Densities at $n\le m\le p^qn$ | Both ratios at most $\gamma^{q+1}$ | `relative`, `relative_asymptotic` |
| Total variation | $\mathrm{TV}(v,u)\le\gamma^q-1+H/b^{q+1}$ | `event_bound` |
| Single cell | $v_i^2/u_i\le\gamma v_i+6/b^2$ | `cell_energy` |
| Pearson divergence | $\chi^2(v\Vert u)\le\gamma^{q+1}-1+6Hp^q/b^{2q+2}$ | `pearson`, `mass2_exact` |
| Two-cell example | $n=k$, omit the last point and isolate it as a singleton | `sharp_event`, `at_length` |

The example has total variation $1/k$ and Pearson divergence $1/(k-1)$. Take $q=1$ for total variation and $q=0$ for Pearson to match the leading constants. The asymptotic deductions use the [prime number theorem](https://dlmf.nist.gov/27.2.E3) on paper. The proof of the digit bound follows [Taranchuk, Corollary 2.1](https://arxiv.org/pdf/1711.04183#page=4) with a prime no greater than the forbidden length. The first section of the Lean file reuses the [Atlas interval and digit definitions](https://github.com/0thernes/erdos-142-atlas/blob/57cd48908931c790f249cc534efabbd5a69147f1/lab/uniform_doubling/Doubling.lean#L1-L166).

## Reproduce

From this directory use [Lean 4.35.0](lean-toolchain), Python 3.12 and optionally Tectonic. No Mathlib or third-party Python packages are needed.

```sh
python -B replay.py
tectonic PrimeWindows.tex
```

The replay compiles the single source with warnings treated as errors and compares all 22 dependency reports. They use only `propext`, `Classical.choice` and `Quot.sound`. Python checks 1,310,710 masks for $3\le k\le12$ and $0\le n\le16$. The partition tests through $n=12$ cover residue partitions and two-interval cuts, including 16,913 Pearson inequalities. The 70 tiny-cell cases exercise the induction below relative length $1/p^2$. The general partition theorem rests on the proof.

The [round-two step budget study](../sa2_step_budget/README.md) concerns a separate linear programming relaxation. Its [roadmap audit](../sa2_step_budget/Roadmap.md) records the evidence for targets 8–28 at pinned revisions. AI agents assisted the research, proofs and writing. Priority and independent peer review remain unverified.
