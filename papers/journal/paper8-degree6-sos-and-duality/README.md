# Paper 8: Degree-6 Sum-of-Squares Linear Blindness and Exact Sherali–Adams Phase Transitions on Progression-Free Hypergraphs

**Author:** Alexander Stephen Donahue (`Alexander S. Donahue`), ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, WA, USA.  
**License:** Apache-2.0.  
**Epistemic Status:** Preprint; not peer reviewed; no minted DOI. **Erdős Problem #142 on $r_k(N)$ remains open.**

## Headline Machine-Checked Results (Zero-Mathlib Lean 4.35.0, 5–6 Independent Kernels)

1. **Critical-Diagonal Order-3 Lasserre Barrier on $H_4(N)$ (`Lasserre3H4Final.lasserre3_H4_linear_barrier_all_N`):**
   Unconditionally for every $N \in \mathbb{N}$, $L_3(H_4(N)) \ge L_3^+(H_4(N)) \ge N/17$ ($D_{17} = 8 \cdot 17^6 = 193{,}100{,}552$), crossing the pure-Bernoulli $r = k - 2$ wall to the critical $r = k - 1 = 3$ threshold via $Q_1$ vertex-completion SoS plus $C_6$ pair-completion moment lifting ($3.82\times$ sharper than $N/65$).
2. **Universal Sub-Diagonal Rook-Duality Laws (`RookFolnerSAExt`, `Round3SATowerSharp`):**
   Closed-form algebraic dual weights eliminating $y_2, \dots, y_{r+1}$ identically for all $k \ge 3$ ($r = 1$), all $k \ge 4$ ($r = 2$), and all $k \ge 5$ ($r = 3$, cubic weights), matching $\mathrm{Rook}(r+1, k-1)$ with zero gap on cardinality-symmetric moments and pinpointing $r = k - 1$ as the exact phase boundary shared with Lasserre/SoS.
3. **Exact Non-Symmetric Cyclic $\mathrm{AGL}(1, \mathbb{F}_p)$ Phase Transitions (`RookFolnerSAExt`, `CyclicSA3H4Transition`):**
   - On $H_3(\mathbb{Z}/p\mathbb{Z})$: exact zero-gap $\mathrm{SA}_3(H_3(\mathbb{Z}/p\mathbb{Z})) / p = 8/21$ for all $p \in \{11, 13, 17, 19\}$.
   - On $H_4(\mathbb{Z}/p\mathbb{Z})$: exact integrality-to-Rook phase transition at $p = 13$ — integrally exact at $p = 7$ ($\mathrm{SA}_3 = 4 = \alpha_4$) and $p = 11$ ($\mathrm{SA}_3 = 6 = \alpha_4$), collapsing to the exact universal Rook barrier $\mathrm{SA}_3 / p = 39/73$ at $p = 13$ ($> 6/13$) and $p = 17$ ($> 8/17$).
4. **Sharp Følner Tower & Continuous Exact $\mathrm{SA}_2$ Ladder Through $k = 12$ (`RookFolnerSAExt`, `Round3SATowerSharp`, `SA2ExactLadderExt`):**
   - Exact zero-gap limits $\lim \mathrm{SA}_2(H_6(N))/N = 105/136$, $\lim \mathrm{SA}_2(H_8(N))/N = 301/358$, and $\lim \mathrm{SA}_2(H_{12}(N))/N = 1221/1354$, plus tight $k = 11$ window $910/1021 \le \mathrm{SA}_2(H_{11}) \le 41/46$ (width $1/46966$).
   - Sharp Round-3 and Round-4 Følner upper limits: $\mathrm{SA}_3(H_3) \le 192/497 < 24/61$, $\mathrm{SA}_3(H_4) \le 12672/23197 < 2589/4642$, $\mathrm{SA}_3(H_5) \le 30071800/45541347 < 2/3 < 7/10$, $\mathrm{SA}_3(H_6) \le 9061210/12349019 < 3/4$, and $\mathrm{SA}_4(H_3) \le 220840/600631 < 3/8$.

## Artifacts

- Source: [`main.tex`](main.tex), [`refs.bib`](refs.bib)
- Frozen PDF: [`dist/Donahue_2026_degree6_sos_and_duality.pdf`](dist/Donahue_2026_degree6_sos_and_duality.pdf)
- Clean-room arXiv bundle: [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- Checksums: [`dist/SHA256SUMS`](dist/SHA256SUMS)
