# Spectral/Sum-of-Squares Lower Bounds and Cyclic Prime Integrality Gaps on $H_3$

**Unrefereed independent preprint** accompanying the standalone 18-module 5-kernel Lean 4.35.0 project [`lab/neon_spectral_sos/`](../README.md) inside the Erdős #142 Atlas (`0thernes/erdos-142-atlas`).

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
- **PDF:** [Donahue_2026_erdos142_spectral_sos_frontier.pdf](Donahue_2026_erdos142_spectral_sos_frontier.pdf)
- **LaTeX Source:** [main.tex](main.tex)
- **License:** Apache-2.0 (`LICENSE`, `NOTICE`); OEIS data remain under CC BY-SA 4.0.

> **Epistemic boundary:** Erdős Problem #142 remains **open** for every $k \ge 3$, and whether fixed-level Lasserre/SoS relaxations $L_t(H_3(N))$ remain $\Omega(N)$ or drop to $o(N)$ (Open Problem Q7) remains open.

## Summary of Machine-Checked Results

1. **Unconditional All-$N$ Lasserre Lower Bound:** $L_2(H_3(N)) \ge N^{2/3}/2$ for every $N \ge 1{,}000$, proved inside zero-Mathlib Lean 4.35.0 across 5 independent Lean kernels.
2. **Cyclic capacities and integer floors.** For primes from 5 through 37, $\lfloor L_2(\mathbb{Z}_p)\rfloor = \operatorname{cap}_3(\mathbb{Z}_p)$. The first prime gap surviving the floor occurs at 41. [The unrounded optimum exceeds capacity at 23 and 29](../../angle16_kernel/README.md).
3. **Interval Thresholds & 0-Axiom Avoider–Enforcer Parity Paradox:** Interval $L_2(H_3(N))/N < 0.400$ at $N = 28, 29$ and a zero-axiom formalization of the non-monotone 3-AP Avoider–Enforcer parity flip.

## Rebuild Command

```powershell
tectonic --only-cached lab/neon_spectral_sos/paper/main.tex
```
