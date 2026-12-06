# Paper 6 — Zero-Mathlib Multi-Kernel Lean 4 Certification and Adversarial Statement-Fidelity Verification in Experimental Combinatorics

- **Target Venue:** *CPP* / *ITP* / *Journal of Automated Reasoning (JAR)*
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Epistemic Scope:** Formal-methods architecture, pure-kernel proof engines (Binary-Totalizer `LeanLRAT`, depth-3 streaming quadtree SoS, `STrie8` radix strategy tries, binary-trie LP duals), standalone 6-kernel Palomar contract (`lean/palomar_higher_lasserre/`) and 8-language cross-verification chain (`lab/higher_lasserre_chain/`), five empirical statement-fidelity case studies (`Vacuity`, `E33/E34`, `SG(16,3)`, 32-bit dump overflow, `H_4` confounder), and pre-registered QRNG/Moonlab null methodology (`NEON4-QRNG-RCT-2026-12-01` and `moonlab_qgtl_qrng_receipt.txt`). Erdős Problem #142 remains open.
- **Artifacts:**
  - `main.tex`, `refs.bib`
  - `dist/Donahue_2026_lean_multiagent_verification.pdf`
  - `dist/arxiv_submission.tar.gz`
  - `dist/SHA256SUMS`

## Build & Replay

```powershell
python scripts/build_journal_paper.py papers/journal/paper6-lean-multiagent-verification Donahue_2026_lean_multiagent_verification
python -B scripts/lean_sorry_fence_audit.py
python -B -m unittest lab/tests/test_monograph_integrity.py -v
```
