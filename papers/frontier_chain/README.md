# Frontier Closures for Erdős Problem #142: Q14, Q9, and Six-Term Roth Escapes

**Unrefereed independent preprint** accompanying the Erdős #142 Atlas (`0thernes/erdos-142-atlas`).

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
- **PDF:** [erdos142_q14_q9_k6_frontier.pdf](erdos142_q14_q9_k6_frontier.pdf)
- **LaTeX Source:** [erdos142_q14_q9_k6_frontier.tex](erdos142_q14_q9_k6_frontier.tex)
- **License:** Apache-2.0 (`LICENSE`, `NOTICE`); OEIS data remain under CC BY-SA 4.0.

> **Epistemic boundary:** Erdős Problem #142 remains **open** for every $k \ge 3$. This preprint documents finite positional-game, counting, bounded-difference, affine-geometry, and LP-relaxation results only.

## Summary of Machine-Checked and Dual-Verified Results

1. **Open Problem Q14 (5-AP Maker–Breaker):** Exact Maker-first threshold $M_{\mathrm{MF}}(5) = 28$ (`lean/MakerBreaker5APFinal.lean` for all $N \ge 28$ + dual C++20 and Safe Rust solvers for $N \le 27$) and Breaker-first bracket $31 \le M_{\mathrm{BF}}(5) \le 37$.
2. **Open Problem Q9 & OI24 (Log-Concavity):** Independent Rust and Zig top-tail counts across $87 \le N \le 100$ (closing OI24) and discovery of the top-coefficient log-concavity failure at jump point $N = 104$ ($r_3(104) = 28$, $\rho \approx 0.937430 < 1$).
3. **Six-Term Hidden Roth-Escape Cascade Ceiling:** Constructive zero-Mathlib Lean 4.35.0 proof (`lean/RothEscapeCascade.lean`, `[propext, Quot.sound]` only) of $\sup_{P \ge 8} \operatorname{cap}_6(\mathbb{Z}_P)/P \le 2/3$, separating $\beta_6(7) = 28/41$, $\beta_6(8) = 277/412$, and $\beta_6(9) = 75/112$ above all globally cyclic $6$-AP-free sets.
4. **Independent Cross-Certifications:** Independent binary-trie Lean closure of P1 Theorem 5.13 (`lean/SA2FullCerts.lean`) and sharper self-contained 155-plane double-counting proof of $\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) = 42$ (`lean/H5AffineCap.lean`).

## Rebuild Command

```powershell
tectonic --only-cached papers/frontier_chain/erdos142_q14_q9_k6_frontier.tex
```
