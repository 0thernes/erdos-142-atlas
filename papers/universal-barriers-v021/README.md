# Universal Barriers Monograph (`papers/universal-barriers-v021/`)

**Title:** *Exact Progression-Free Phase Transitions in $(\mathbb{Z}/4\mathbb{Z})^n$, Sharp Lasserre and Four-Level Sherali–Adams Barriers, and Pure-GMP Misère $4$-AP Closure*

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
- **Date:** December 6, 2026
- **License:** Apache-2.0
- **Epistemic Status:** Preprint; not peer reviewed; no minted DOI. **Erdős Problem #142 on $r_k(N)$ remains open.**

## Compiled Artifacts (`dist/`)

- `dist/Donahue_2026_universal_barriers_z4_sa_ae.pdf`: `9` pages, `190,616` bytes (`0` TeX warnings, `0` Overfull `\hbox`), SHA-256 `9965b354a201432ecd5a87769e9a9e94eadd4bded8ae4d4309f5a313048e05a4`
- `dist/arxiv_submission.tar.gz`: clean-room bundle (`main.bbl`, `main.tex`, `refs.bib`), `19,302` bytes, SHA-256 `2f7de3b3908db449e468afffe18cf3441119b29d15afd246fb7cdf2f89ad6ea7`
- `dist/SHA256SUMS`: sealed digest manifest guarded by [`lab/tests/test_universal_barriers_v021.py`](../../lab/tests/test_universal_barriers_v021.py)

## Rebuilding & Verification

```powershell
python -B scripts/build_journal_paper.py papers/universal-barriers-v021 Donahue_2026_universal_barriers_z4_sa_ae
python -B -m unittest lab/tests/test_universal_barriers_v021.py -v
```
