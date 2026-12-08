# External Submission Package — Erdős #142 Atlas (`v0.24.0`, Edition 12.0)

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes/erdos-142-atlas`
- **License:** Apache-2.0 (referenced OEIS sequences retain CC BY-SA 4.0)
- **Epistemic & Platform Integrity Notice:** **No external submission has been transmitted automatically, and no arXiv identifier or Zenodo DOI is fabricated here.** Every manuscript is an unrefereed preprint, **Erdős Problem #142 on $r_k(N)$ remains open**, and AI-assistance disclosure is included transparently in every submission bundle in compliance with arXiv endorsement/attestation and Zenodo depositor AI policies.

---

## 1. Clean-Room Verified arXiv Submission Tarballs (Headline Priority Queue)

All five priority single-topic pure-mathematics manuscripts below were **clean-room compile-tested** on `2026-12-07` by extracting each `dist/arxiv_submission.tar.gz` into a fresh empty temporary directory and compiling `main.tex` from scratch via Tectonic (`0` errors, `0` warnings, `0` overfull `\hbox`es, exact member set `["main.bbl", "main.tex", "refs.bib"]`, strictly zero quantum/QRNG mentions). All 22 registered manuscripts (Papers 1–21, incl. 2a/2b) pass `lab/tests/test_journal_papers.py` (`10/10`).

| Priority | Paper | Primary / Cross-List arXiv Categories | Tarball Path & SHA-256 (16-hex) | Compiled PDF SHA-256 (16-hex) | Clean-Room Compile |
|---:|---|---|---|---|---|
| **1** | **Paper 15** — *Decoupled Multi-Species Slope-Tilted Reducible Towers ($C' < 2.15549$, conditional on the transfer, unrefereed) & All-Order Sub-Krawtchouk Localizing Lasserre Barriers* | `math.CO` (cross: `math.NT`, `math.OC`, `cs.LO`) | [`paper15-.../arxiv_submission.tar.gz`](../papers/journal/paper15-multispecies-towers-and-subkrawtchouk-sos/dist/arxiv_submission.tar.gz) (`0fb850f52a826402`) | [`Donahue_2026_multispecies_towers_and_subkrawtchouk_sos.pdf`](../papers/journal/paper15-multispecies-towers-and-subkrawtchouk-sos/dist/Donahue_2026_multispecies_towers_and_subkrawtchouk_sos.pdf) | **PASS** (`0` err, `0` warn, `0` overfull) |
| **2** | **Paper 21** — *Two-Sided Degree-6 Sum-of-Squares Cap-Set Sandwiches, Exact Floor Separation on $\mathbb{F}_3^3$, and Universal Coprime-Step Prime-Resonance Laws in Sherali–Adams* | `math.CO` (cross: `math.OC`, `cs.CC`, `cs.LO`) | [`paper21-.../arxiv_submission.tar.gz`](../papers/journal/paper21-capset-deg6-sandwich-and-prime-resonance/dist/arxiv_submission.tar.gz) (`a06b3537f49ab768`) | [`Donahue_2026_capset_deg6_sandwich_and_prime_resonance.pdf`](../papers/journal/paper21-capset-deg6-sandwich-and-prime-resonance/dist/Donahue_2026_capset_deg6_sandwich_and_prime_resonance.pdf) (`bcc40fabb36c034d`) | **PASS** (`0` err, `0` warn, `0` overfull) |
| **3** | **Paper 20** — *Unconditional Degree-6 Sum-of-Squares Cap-Set Phase Transitions, Exact Maker–Breaker Threshold $M_{\mathrm{BF}}(5) = 32$, and Exact Bounded-Difference Cutoff Closures* | `math.CO` (cross: `math.OC`, `cs.LO`) | [`paper20-.../arxiv_submission.tar.gz`](../papers/journal/paper20-degree6-capset-phase-and-exact-frontiers/dist/arxiv_submission.tar.gz) (`89293718d1cb61a3`) | [`Donahue_2026_degree6_capset_phase_and_exact_frontiers.pdf`](../papers/journal/paper20-degree6-capset-phase-and-exact-frontiers/dist/Donahue_2026_degree6_capset_phase_and_exact_frontiers.pdf) (`db273495d282d18d`) | **PASS** (`0` err, `0` warn, `0` overfull) |
| **4** | **Paper 13** — *Critical-Diagonal Sum-of-Squares Blindness ($\forall r \ge 3$) and Full 2D-Plane Rook Duality* | `math.CO` (cross: `math.OC`, `cs.LO`) | [`paper13-.../arxiv_submission.tar.gz`](../papers/journal/paper13-critical-lasserre-and-universal-rook-duality/dist/arxiv_submission.tar.gz) (`605ac65d9c87f15c`) | [`Donahue_2026_critical_lasserre_and_universal_rook_duality.pdf`](../papers/journal/paper13-critical-lasserre-and-universal-rook-duality/dist/Donahue_2026_critical_lasserre_and_universal_rook_duality.pdf) | **PASS** (`0` err, `0` warn, `0` overfull) |
| **5** | **Paper 14** — *Exact Hierarchy Boundaries: All-Order Rook Duality, Sub-Critical Localizing Lasserre Barriers, and Exact Zero-Float Q8 Closure ($N_0 = 50$)* | `math.CO` (cross: `math.OC`, `cs.LO`) | [`paper14-.../arxiv_submission.tar.gz`](../papers/journal/paper14-exact-hierarchy-boundaries/dist/arxiv_submission.tar.gz) (`58f1cada3580473f`) | [`Donahue_2026_exact_hierarchy_boundaries.pdf`](../papers/journal/paper14-exact-hierarchy-boundaries/dist/Donahue_2026_exact_hierarchy_boundaries.pdf) | **PASS** (`0` err, `0` warn, `0` overfull) |

Full table of all 22 single-topic manuscripts and SHA-256 digests: [`papers/journal/INDEX.md`](../papers/journal/INDEX.md).

### arXiv Submission Policy Checklist (Human-Action Steps)
1. **Endorsement (`math.CO`):** Confirm active `math.CO` endorsement on `arxiv.org` (first-time submitters in `math.CO` require endorsement from an active `math.CO` author; do not upload before endorsement is granted).
2. **Upload:** Upload the exact `dist/arxiv_submission.tar.gz` file directly (`main.tex`, `main.bbl`, `refs.bib` already pre-packaged).
3. **Comments field:** Include exact page count, Lean 4.35.0 repository link (`https://github.com/0thernes/erdos-142-atlas`), and concise AI-assistance disclosure matching the manuscript's *Verification Boundaries & AI Disclosure* section.
4. **Post-announcement update:** Once arXiv assigns a real `arXiv:2612.xxxxx` ID, record it in `SOURCES.md`, `papers/journal/INDEX.md`, and `0thernes-research-archive`.

---

## 2. Zenodo Archival Deposit Package (`.zenodo.json`)

A validated root [`.zenodo.json`](../.zenodo.json) manifest is committed to `main` so that enabling the GitHub–Zenodo webhook on `0thernes/erdos-142-atlas` automatically populates the Zenodo deposit metadata on release `v0.24.0` (or can be used directly for a manual Zenodo upload of the frozen release tarball and PDFs):

- **Creator:** `Donahue, Alexander Stephen` (`ORCID 0009-0006-8168-9648`), `Independent Researcher, Spokane, WA, USA`
- **License:** `Apache-2.0` (`access_right: open`)
- **AI & Preprint Compliance:** Explicitly notes unrefereed preprint status, open status of Erdős #142, and transparent AI-assistance disclosure in both `description` and `notes`.
- **Human-Action Steps:**
  1. Sign in to `https://zenodo.org` with ORCID `0009-0006-8168-9648`.
  2. Toggle `0thernes/erdos-142-atlas` ON under *Settings → GitHub*, or create a manual Software/Publication deposit uploading the `v0.24.0` release assets + `SHA256SUMS`.
  3. Record the real Zenodo-minted DOI back into `README.md`, `CITATION.cff`, and `0thernes-research-archive` **only after** Zenodo issues it.

---

## 3. Palomar Registry Verification Package Inventory (`lean/palomar_*`)

All **16** standalone Palomar packages under `lean/palomar_*` were audited on `2026-12-07`: **16/16** have valid `comparator.json`, `formalization.yaml`, `Solution.lean`, **0 `.lake/` cache leftovers**, and **0 `sorry`/`admit`/`native_decide`/custom-axiom violations**; **15/16** enforce a strictly **zero-import** `Challenge.lean` contract (all packages from `v0.21` onward). Companion repo `0thernes/erdos-142-ten-frontiers` (`S69`, commit `e7743b1`) already passed Palomar Verification run `47797655245` and `codex:gpt-6.2-sol` editorial review.

| Package (`lean/...`) | `Challenge.lean` Imports | `comparator.json` | `formalization.yaml` | 6-Kernel Receipt | Primary Paper / Result |
|---|---:|---|---|---|---|
| `palomar_tilted_unified` | `0` | Valid | Valid | `six_kernel_receipt.txt` | Paper 12 (`r_∞ ≥ 0.559323`, sharded CI build) |
| `palomar_multispecies_chain` | `0` | Valid | Valid | `six_kernel_receipt.txt` | Paper 15 (3-species Behrend + sub-Krawtchouk SoS) |
| `palomar_capset_deg6_sandwich` | `0` | Valid | Valid | `six_kernel_receipt.txt` | Paper 21 (`[1/6, 47/200]` sandwich, $\mathbb{F}_3^3$, `SA_2` no-go) |
| `palomar_capset_degree6` | `0` | Valid | Valid | `six_kernel_receipt.txt` | Paper 20 (Degree-6 cap-set phase transition) |
| `palomar_v023_critical_duality` | `0` | Valid | Valid | `six_kernel_receipt.txt` | Paper 13 (Critical-diagonal $\forall r \ge 3$ + 2D Rook duality) |
| `palomar_critical_diagonal_v23` | `0` | Valid | Valid | `six_kernel_receipt.txt` | Paper 16 (Critical-diagonal 4-link chain + saturation) |
| `palomar_critical_sos` | `0` | Valid | Valid | `six_kernel_receipt.txt` | Paper 17 (Critical SoS + cyclic $L_3(\mathbb{Z}/p\mathbb{Z})$) |
| `palomar_ag26_universal` | `0` | Valid | Valid | `six_kernel_receipt.txt` | Paper 18 (All-$k$ towers, odd-abelian SoS, $k=10$ ladder) |
| `palomar_ag27_spectral_sos` | `0` | Valid | Valid | `six_kernel_receipt.txt` | Paper 19 (Walsh–Hoffman $\mathbb{Z}_4^n$, 2D localizing SoS) |
| `palomar_capset_l3` | `0` | Valid | Valid | `six_kernel_receipt.txt` | Paper 9 (Degree-4/6 cap-set SoS barriers) |
| `palomar_critical_lasserre` | `0` | Valid | Valid | — | Critical Lasserre linear barriers |
| `palomar_higher_lasserre` | `0` | Valid | Valid | — | Higher-order bounded-codegree Lasserre barriers |
| `palomar_obstruction_chain` | `0` | Valid | Valid | — | Algebraic & polynomial obstruction chain |
| `palomar_v021` | `0` | Valid | Valid | — | `v0.21` unified frontier contract |
| `palomar_z4_hadamard` | `0` | Valid | Valid | — | Paper 11 (`(\mathbb{Z}/4\mathbb{Z})^4` exact & Hadamard) |
| `palomar_frontier_chain` | `6` (legacy) | Valid | Valid | — | Legacy `v0.21` multi-module chain |

### Palomar Registry Human-Action Steps
1. Select a priority zero-import package (recommended first submissions: `palomar_tilted_unified`, `palomar_multispecies_chain`, or `palomar_capset_deg6_sandwich`).
2. Publish as a clean single-package repository (matching the `0thernes/erdos-142-ten-frontiers` template) or reference its pinned `v0.24.0` commit/tag on `https://palomar-registry.org/`.
3. Record each issued `PALOMAR-YYYY-MM-DD-NNNNNN` registry ID in `SOURCES.md` only after Palomar Registry merges it.
