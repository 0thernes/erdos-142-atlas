# Grok seat — sources (live sweep)

All fetches were made on **2026-11-29 PT** (box clock is UTC: local copies show mtimes of 2026-11-30 07:45–08:10 UTC, which is 2026-11-29 23:45 PT to 2026-11-30 00:10 PT). Local copies are in the seat workspace `/workspace/erdos142/fetch/`. They are **not** shipped in the zip because of copyright and size; their hashes are given below so anyone can re-fetch and compare.
Tiers follow the repo's `SOURCES.md`: P = primary/peer or arXiv primary, S = secondary, W = web/unrefereed. **AI** marks an AI-generated source.

| id | source | date (source) | tier | URL | local copy sha256 (first 16) | used for |
|---|---|---|---|---|---|---|
| G-S01 | erdosproblems.com #142 (text, $10000, forum: one post by jleng01, 2026-08-09) | live | P | https://www.erdosproblems.com/142 | (html not kept) | problem text, prize |
| G-S02 | erdosproblems.com #3 ("now known for all k≥3") | live | P | https://www.erdosproblems.com/3 | — | R22 |
| G-S03 | teorth/erdosproblems `data/problems.yaml` | 2026-11-29 | P | https://github.com/teorth/erdosproblems | fb98e00a5a683c6e | R19, R20 (#139, #140, #142 status) |
| G-S04 | Raghavan, arXiv 2603.27045 (v1 2026-03-27, v2 2026-05-01, v3 2026-05-15) | 2026 | P (unrefereed) | https://arxiv.org/abs/2603.27045 | 11ecfc22cb19ff23 (abs page) | R11, R12, R13, R15, CP16 |
| G-S05 | Kıral, "Removing a Logarithmic Loss in a Bound for Roth's Theorem", Zenodo 24643030, created 2026-11-29T05:31:25Z = 2026-11-28 21:31 PT | 2026 | W, **AI** | https://doi.org/10.5281/zenodo.24643030 | pdf 79ff82a899e22253; json 9bfc062b5ce312b5 | R12, R57 |
| G-S06 | Formal Conjectures `FormalConjectures/ErdosProblems/142.lean` (upstream main d0fda09, 2026-11-29; c55b4a3 = PR #7990, 2026-11-23) | 2026 | P | https://github.com/google-deepmind/formal-conjectures | 7ed339a865dc0d03 | R30–R33, R50, R51 |
| G-S07 | Formal Conjectures AP definitions (`IsAPOfLengthWith`, d : ℕ, card = l) | 2026 | P | same repo | 62f0a0987d49c5db | R31 |
| G-S08 | OpenAI `math` repo: Model.lean (QuantitativeDensityBound) | 2026-10 | P, **AI** | https://github.com/openai/math | 35a9de981b6ca7c2 | R03, R34 |
| G-S09 | OpenAI "Quasipolynomial Bounds for Arithmetic Progressions" (198 pp) | 2026-09 | P (paper-only), **AI** | https://github.com/openai/math | 481eaf7730dc4d58 | R03, R46 |
| G-S10 | OpenAI preprint listing (761 entries) | 2026-11-29 | S, **AI** | https://github.com/openai/math | 207ee61bffbb5630 | R46 |
| G-S11 | OpenAI van der Waerden manuscript | 2026 | P (paper-only), **AI** | https://github.com/openai/math | 042acea33a57b58d | R06 |
| G-S12 | Tao, crowdsourced optimization constants (blog 2026-01-22 and site) | 2026 | S | https://teorth.github.io/optimizationproblems/ ; https://terrytao.wordpress.com/2026/01/22/a-crowdsourced-repository-for-optimization-constants/ | 91beb489c61287d8 | R07, R43 |
| G-S13 | Kelley–Meka, arXiv 2302.05537 (intro quotes Sanders with (loglog N)^6) | 2023 | P | https://arxiv.org/abs/2302.05537 | — | R01, R04 |
| G-S14 | Bloom, arXiv 1405.5800 ((loglog N)^4/log N) | 2014 | P | https://arxiv.org/abs/1405.5800 | — | R04 |
| G-S15 | Elsholtz–Hunter–Proske–Sauermann (EHPS), arXiv 2406.12290 | 2024 | P | https://arxiv.org/abs/2406.12290 | — | R47, R64 |
| G-S16 | Cao, arXiv 2609.31798 (w(3,k) ≥ k^{Ω(log k)}; Thm 1.4 upper bound) | 2026 | P | https://arxiv.org/abs/2609.31798 | — | R16, R17, CP17 |
| G-S17 | Sabatini, arXiv 2611.14464 | 2026 | P | https://arxiv.org/abs/2611.14464 | — | R14 |
| G-S18 | Jaber–Liu–Lovett–Ostuni–Sawhney, corners, arXiv 2504.07006 | 2025 | P | https://arxiv.org/abs/2504.07006 | — | R18 |
| G-S19 | Hefty–Horn–King–Pfender, R(3,k) ≥ (1/2+o(1))k²/log k, arXiv 2510.19718 | 2025 | P | https://arxiv.org/abs/2510.19718 | — | R05 |
| G-S20 | Wang–Zahl, Kakeya sets in R³, arXiv 2502.17655 | 2025 | P | https://arxiv.org/abs/2502.17655 | — | R08 |
| G-S21 | Lu, cap set lower bound 2.2292, arXiv 2611.30110 (as listed on Tao's page) | 2026 | P | https://arxiv.org/abs/2611.30110 | — | R07 |
| G-S22 | Ergezer, arXiv 2606.04016 (r_3(212) ∈ {43,44}; DRAT/LRAT released), dated 2026-08-24 | 2026 | P | https://arxiv.org/abs/2606.04016 | (html read) | R56, R67, R69 |
| G-S23 | Morris–Ortega–Rué, arXiv 2607.17746 (3 authors confirmed) | 2026 | P | https://arxiv.org/abs/2607.17746 | — | dedupe only |
| G-S24 | Pollard + OpenAI Codex, projectdiderot | 2026-11-27 | S, **AI** | https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d | — | R35 |
| G-S25 | OEIS b-files A003002–A003005 (Cariboni extension for A003002) | live | P | https://oeis.org/A003002/b003002.txt (and A003003–A003005) | 6efd1e6a… d6c2fd25… 4411f3d8… 40494313… | lab G1, G2 |
| G-S26 | Keleti, "Construction of 1-dimensional subsets of the reals not containing similar copies of given patterns" | 2008 | P | https://keletita.web.elte.hu/papers/triples.pdf | (search result only) | R53, labelled reported |
| G-S27 | Łaba–Pramanik, arXiv 0712.3882 | 2009 | P | https://arxiv.org/abs/0712.3882 | (search result only) | R53, labelled reported |

## Not re-fetched (cited from memory or the repo, labelled `reported`)
Gowers' van der Waerden bound, Berlekamp's bound, Furstenberg–Katznelson 1991, Polymath DHJ (Annals 175, 2012), Guth–Katz (Annals 2015), Mahaney 1982, Shearer's R(3,k) upper bound. These are used only for correcting rows R06, R09, R10, R60 and R05. Each of those rows carries the label `reported` (or `derived` where the argument is elementary).

## Negative sweep results (kept)
- erdosproblems.com/142 forum: one post only (jleng01, 2026-08-09); no claimed solution.
- This sweep found no paper, refereed or not, claiming a k=3 exponent above 1/6 as of 2026-11-29 PT. Kıral claims only to remove the loglog factor, which leaves the exponent at 1/6. The sweep was not exhaustive.
- No public human digest of Kıral's note was found.
