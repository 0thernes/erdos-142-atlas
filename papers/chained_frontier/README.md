# Chained Structural Theorems Around Erdős Problem #142

**Unrefereed independent technical preprint** accompanying the Erdős #142 Atlas (`0thernes/erdos-142-atlas`).

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
- **PDF:** [erdos142_chained_breakthroughs.pdf](erdos142_chained_breakthroughs.pdf)
- **LaTeX Source:** [erdos142_chained_breakthroughs.tex](erdos142_chained_breakthroughs.tex)
- **License:** Apache-2.0 (`LICENSE`, `NOTICE`); OEIS data remain under CC BY-SA 4.0.

> **Epistemic boundary:** Erdős Problem #142 remains **open** for every $k \ge 3$. No theorem in this monograph improves asymptotic bounds on $r_k(N)$.

## Summary of Linked Results

1. **Link 1 — Convex Hierarchy Blindness & Erratum E34 (`lean/SAHierarchyBlindness.lean`):** Formal refutation of `SA2DualSoundness.SA2Feasible`, exact symmetric round-2 optimum $6/13$, and hypergeometric all-level lower bound $\mathrm{SA}_t(H_k(N)) \ge \frac{k-1}{t+k}N$.
2. **Link 2 — Universal Exponent-4 Group Bound & Infinite-Dimensional $(\mathbb{Z}/4\mathbb{Z})^n$ Dichotomy (`lean/Exponent4GroupBound.lean`, `lean/Z4RankObstruction.lean`):** Search-free proof of $2\lvert S\rvert \le \lvert G\rvert + \lvert G[2]\rvert$ and the sharp dichotomy $\alpha_4((\mathbb{Z}/4\mathbb{Z})^n) \le 2^{n-1}(2^n + 1)$ with equality if and only if $n \in \{1, 2, 3\}$ (and $120 \le \alpha_4((\mathbb{Z}/4\mathbb{Z})^4) \le 135$).
3. **Link 3 — Uniform All-$k$ Lossless State Compression & Six-Term Ladder (`lean/GeneralCompression.lean`, `lean/HigherCutoffsFrontier.lean`):** Uniform lossless compression for all $k \ge 3$ and dual Zig/Safe-Rust verified six-term densities through $D = 10$ plus $13/20 \le \beta_6(11) \le 15/23$.
4. **Link 4 — Native Multi-Language Diagnostic Bridges (`lab/tsotchke_quantum_bridges/`):** Compiled Eshkol automatic differentiation, Moonlab bipartite entanglement, QGTL Fubini–Study susceptibility, and a transparent null-advantage QRNG control study.

## Rebuild Command

```powershell
tectonic --only-cached papers/chained_frontier/erdos142_chained_breakthroughs.tex
```
