# Paper 16 — Universal Critical-Diagonal Sum-of-Squares Blindness, All-Primes Cap-Set Separations, Odd Baer Hypergraph Isomorphism, and Sharp Interval Saturation

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0
- **Epistemic Status:** Preprint; not peer reviewed; no minted DOI. **Erdős Problem #142 remains open.**
- **Scope:** Pure mathematics & six-kernel Lean 4.35.0 formal verification (strictly isolated from exploratory quantum/QRNG diagnostics in `lab/critical_diagonal_chain/`).

## Four Interlocked Formalized Links (`CD26`)

1. **Link 1 (`lean/LasserreCriticalDiagonalAllR.lean`):** Unconditional all-order ($\forall r \ge 3$) critical-diagonal ($k = r + 1$) Lasserre linear blindness $L_r^+(H) \ge N / m(r, \Delta_2, \Delta_{\mathrm{pt}})$ via $Q_1$ vertex-completion SoS + $C_{2r}$ shared-completion lifting, specializing to Steiner hypergraphs ($\Delta_2 = 1, \Delta_{\mathrm{pt}} = 0$), $\mathrm{Lines}(\mathbb{F}_4^n)$ (incl. explicit $20$-line $\mathrm{AG}(2,4)$), and all $H_{r+1}(N)$ (incl. Degree-8 $L_4^+(H_5(N))$ and Degree-10 $L_5^+(H_6(N))$).
2. **Link 2 (`lean/Lasserre2AllPrimesCapSet.lean`):** Unconditional Degree-4 SoS linear barrier $L_2^+(H_3(G)) \ge |G|/13$ for every finite `AbelianGroup6` with `HasUniformFive` (identifying the sharp $\det = \pm 5$ mixed-5-torsion resonance on $\mathbb{Z}_5^k \times \mathbb{Z}_7$), proving exponential Ellenberg–Gijswijt integrality gaps across EVERY prime $p \ge 5$ and ALL $n \ge 33$, plus cyclic $M = 5$ and $\gcd(M, 30) = 1$.
3. **Link 3 (`lean/BaerNilpotentAndArfProduct.lean`):** Zero-axiom universal all-$k$ odd Baer hypergraph isomorphism $H_k(G, \cdot) = H_k(G, \oplus)$, explicit quadratic shear $H_k(p_+^{1+2d}) \cong H_k(\mathbb{F}_p^{2d+1})$, $H_k(3_-^{1+2}) \cong H_k(\mathbb{Z}_9 \times \mathbb{Z}_3)$, sharp $p = 2$ Arf–Witt product splitting $\alpha_4(\mathbb{Z}_2^r \times E_d^+) - \alpha_4(\mathbb{Z}_2^r \times E_d^-) = 2^{r+d-1}$ with cross-slice isotropic core rigidity, and the Link 2 $\times$ Link 3 cross-link `oddHeis_baer_lasserre2_crosslink`.
4. **Link 4 (`lean/SharpIntervalSaturation.lean`):** Exact $1.0\sqrt{N}$ interval and cyclic saturation along all $4^n$, sharp universal bound $17\,s_3([0, N))^2 < 36 N$ for all $N \ge 8$ ($s_3 < (6/\sqrt{17})\sqrt{N} \approx 1.45521\sqrt{N}$), exact global supremum $3\,s_3([0, N))^2 \le 8 N$ over all $N \ge 1$ attained uniquely at $N = 6$ ($s_3([0, 6)) = 4$), and $R$-complete forbidden cardinalities $\{3, 5, 6, 7\}$.

## Artifacts

- `main.tex`, `refs.bib`, `main.bbl` — Pure-math AMS-LaTeX source
- `dist/Donahue_2026_critical_diagonal_sos_and_saturation.pdf` — Compiled PDF
- `dist/arxiv_submission.tar.gz` — Clean-room arXiv bundle (`main.bbl`, `main.tex`, `refs.bib`)
- `dist/SHA256SUMS` — Cryptographic SHA-256 manifest
- `lean/VerifyCriticalDiagV23Axioms.lean` — 48/48 standard-axiom audit
- `lean/palomar_critical_diagonal_v23/` — Standalone zero-import Palomar bundle
- `lab/critical_diagonal_chain/receipts/` — Six-kernel Lean receipts & independent native verifier receipts
