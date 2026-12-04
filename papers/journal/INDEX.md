# Single-Topic Journal Submission Suite (`papers/journal/`)

De-bundled, single-topic, submission-ready AMS-LaTeX manuscripts carved cleanly out of the Erdős #142 Atlas (`v0.20.0`, Edition 8.0) without modifying any historical monograph or evidence directory (`AGENTS.md` Hard Rule 7). Pure-mathematics manuscripts (Papers 1–5) are completely isolated from exploratory quantum/QRNG diagnostics; methodology, multi-kernel engineering, statement-fidelity case studies, and pre-registered null diagnostics are consolidated cleanly into Paper 6.

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0 (referenced OEIS sequences retain CC BY-SA 4.0)
- **Epistemic Status:** Preprints; not peer reviewed; no minted DOIs. **Erdős Problem #142 on $r_k(N)$ remains open.**

## Manuscript Inventory

| Paper | Target Venue | Title | Pages / Size | PDF SHA-256 (prefix) | Clean-Room arXiv Bundle | Primary Lean Modules |
|---|---|---|---|---|---|---|
| **Paper 1** | *SIDMA* / *Math. Prog.* | *Exact Sherali–Adams Limits and Rook-Placement Følner Duality on Arithmetic-Progression Hypergraphs* | 9 pp · 176,440 B | [`de6908ecbaab03a1`](paper1-rook-folner-sa/dist/Donahue_2026_rook_folner_sa.pdf) | [`arxiv_submission.tar.gz`](paper1-rook-folner-sa/dist/arxiv_submission.tar.gz) (`d46ed2e0961e85d7`) | `SheraliAdamsUniversal`, `SAHierarchyExact`, `SA2ExactLimit`, `SA2ExactSixThirteenths`, `RookFolnerSA`, `SA2FullCerts` |
| **Paper 2a** | *Designs, Codes & Cryptography* (short note) | *The Exact 3-Cap Number of $\mathrm{AG}(3,5)$ and the Modulus-Five Heisenberg Group: $m_3(\mathrm{AG}(3,5)) = \alpha_4(H_5) = 42$* | 5 pp · 132,312 B | [`3470e4a12da5519d`](paper2a-ag35-cap42/dist/Donahue_2026_ag35_cap42.pdf) | [`arxiv_submission.tar.gz`](paper2a-ag35-cap42/dist/arxiv_submission.tar.gz) (`866bb5437300a269`) | `HeisenbergH5`, `H5AffineCap` (+ dual C++20/Rust 14-orbit pencil refutation) |
| **Paper 2b** | *DCC* / *JCTA* | *Rank Obstruction in $(\mathbb{Z}/4\mathbb{Z})^n$, Commutator Rigidity at Order 64, and Progression-Free Caps in Finite Groups* | 7 pp · 153,739 B | [`5e579f590beafaa8`](paper2b-finite-group-ap4/dist/Donahue_2026_finite_group_ap4.pdf) | [`arxiv_submission.tar.gz`](paper2b-finite-group-ap4/dist/arxiv_submission.tar.gz) (`4ad20ef62ca647b9`) | `Exponent4GroupBound`, `Z4RankObstruction`, `Order64AbelianComplete`, `Order64_Z8xZ8_LRAT`, `Order64CommutatorStaircase`, `NonAbelianInfiniteAP4`, `Extraspecial3APEscape`, `NonAbelianOrder16Atlas`, `NonAbelianOrder32Splitting` |
| **Paper 3** | *SIAM J. Optim.* / *Exp. Math.* | *Linear Blindness of Order-2 Lasserre and Degree-6 Sum-of-Squares Separation on Progression-Free Hypergraphs* | 7 pp · 165,681 B | [`249e494cb08bc626`](paper3-lasserre-sos-barriers/dist/Donahue_2026_lasserre_sos_barriers.pdf) | [`arxiv_submission.tar.gz`](paper3-lasserre-sos-barriers/dist/arxiv_submission.tar.gz) (`f6ab9557b44bb5a6`) | **`Lasserre2LinearBarrier` (`L_2^+(H_3(N)) ≥ N/16`, Q7 closed!)**, `Lasserre2Cert`, `Lasserre3CyclicSOS`, `lab/neon_spectral_sos/`, `lab/q7_linear_l2/` |
| **Paper 4** | *Electronic J. Combinatorics* | *Super-Square-Root Saturation, Prime-Base Lifting, and Exact 4-AP Censuses for Progression-Free Sets* | 5 pp · 140,632 B | [`eacdf6a0f5d74f85`](paper4-ap-saturation/dist/Donahue_2026_ap_saturation.pdf) | [`arxiv_submission.tar.gz`](paper4-ap-saturation/dist/arxiv_submission.tar.gz) (`9004ba98c3e0b026`) | `SaturationK4Theory`, `SaturationEnergyGap`, `PrimeBaseSaturation`, `SaturationK4Exact` |
| **Paper 5** | *Experimental Mathematics* | *Bounded-Difference Progression-Free Densities Beyond Raff–Zeilberger: Exact Ladders, Orbit Stability, and Hyper-Periodic Roth Escapes* | 5 pp · 130,812 B | [`7a1cc42115334c0a`](paper5-bounded-difference-cutoffs/dist/Donahue_2026_bounded_difference_cutoffs.pdf) | [`arxiv_submission.tar.gz`](paper5-bounded-difference-cutoffs/dist/arxiv_submission.tar.gz) (`44bacda259663ca8`) | `GeneralCompression`, `Cutoff19/52/65/69Plateau`, `Cutoff23/27Plateau`, `Cutoff5_25`, `HigherCutoffsFrontier`, `RothEscapeCascade` |
| **Paper 6** | *CPP* / *ITP* / *JAR* | *Zero-Mathlib Multi-Kernel Lean 4 Certification and Adversarial Statement-Fidelity Verification in Experimental Combinatorics* | 5 pp · 114,394 B | [`73266589b6cf71b7`](paper6-lean-multiagent-verification/dist/Donahue_2026_lean_multiagent_verification.pdf) | [`arxiv_submission.tar.gz`](paper6-lean-multiagent-verification/dist/arxiv_submission.tar.gz) (`522c4416fd98c959`) | `LeanLRAT`, `Order64N8Engine`, `Staircase64SplitEngine`, `Lasserre2CyclicStream`, `ErdosSelfridgeKAP`, `AvoiderEnforcerOscillation`, `SA2FullCertEngine`, `NonAbelianOrder16Atlas` |

## Automated Integrity Verification

All 7 manuscripts are permanently guarded by [`lab/tests/test_journal_papers.py`](../../lab/tests/test_journal_papers.py) (verifying zero forbidden bibliography patterns, legal/ORCID/Apache-2.0 hygiene, required Playbook v1.3 Gold Standard sections, AMS-LaTeX hygiene, A24 PDF size `< 5 MiB`, exact SHA-256 disk parity, clean-room `arxiv_submission.tar.gz` members `["main.bbl", "main.tex", "refs.bib"]`, exact BibTeX citation parity, zero quantum/QRNG clutter in pure-math Papers 1–5, and live verbatim Lean symbol parity):

```powershell
python -B -m unittest lab/tests/test_journal_papers.py -v
```
