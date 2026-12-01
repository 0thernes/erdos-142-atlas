# Lane C audit, 1 December 2026: the Pages site and the research dossier

AI-assisted working document, not peer-reviewed. Erdős Problem #142 is open; nothing here changes a bound on r_k(N).

## Summary

The site now publishes the current, multi-system **Erdős #142 Research Dossier** at `/dossier.html` (source `site/dossier.html`, about 0.5 MB, generated). It keeps the front page's layout, contents rail, exponent-window figure, typography and light and dark tokens, and is titled without reference to any single model. Part I (sections C1 to C12) is generated from the registers at build time:

1. At a glance (generated tiles).
2. The problem, with a diagram of the three flows N, D and k.
3. The frontier for k = 3, k = 4 and k ≥ 5: each bound with its status, register label, who checked it here and the register id. Adds Elsholtz–Roth, arXiv:2611.40206v1 (natural-log constant below 2.17035), label `reported`.
4. The 2026 AI wave, with grades and whether a different model family checked each claim. Adds Yang, arXiv:2611.39808v1, label `reported`.
5. The bounded-difference ladders for k = 3, 4 and 5, with an inline SVG step chart, every value read from `lab/out/beta3.csv`, `grok-dossier/beta_ladder/k_ladder.json`, Neon's claim C38 or a BOUND_ZOO row. After the rebase this includes the new enclosure 2/5 ≤ β₄(D) ≤ 11/27 for 27 ≤ D ≤ 34 (AST427B).
6. Exact values, the r₃(212) witness and the SAT receipt table (counted by `site/live_status.py`).
7. Formalization status with caveats (vacuous formal target, hypotheses checked externally, OpenAI Lean not replayed).
8. Results of the atlas's own seats and their independent checks.
9. Register counts and finding classes, computed by `register_counts()`.
10. Sub-problems and next steps.
11. Contributors: every system the director names (MiniMax, GrokBot, Codex, Antigravity, OpenCode Go, GLM, Abliterate, DeepSeek, GPT, Fable, Opus, Neon, Grok) resolved through `grok-dossier/pages/contributors.json`. DeepSeek is shown as having no evidence in the repository; Antigravity as a platform; Abliterate, GLM and OpenCode Go as aliases of one seat.
12. Methods and limitations, with a verification-pipeline diagram.

Part II is the 30 November narrative, unchanged, with the contributor synthesis.

## What was checked

- Every site page for raw notation, stale frontier statements, glyphs and dashes. The Lean and certificate pages printed raw TeX and ASCII mathematics (LC01); fixed with `site/notation.py`.
- The front-page status box: Elsholtz–Roth and the cutoff 27–34 enclosure added (LC09). The 1/9 exponent appears only as an arXiv-only, superseded result.
- BOUND_ZOO rows used by the dossier: stale B023, label semantics of B003 and the preprint dependence of B028 are recorded as handoffs (LC05, LC06, LC14), since BOUND_ZOO is outside this lane.
- Contributor provenance for every named system, against `contributors.json`, `seats/PROVENANCE.md` and the seat reports. No contribution was invented.
- The two arXiv abstracts could not be re-fetched in this lane (LC07).

## How the numbers are generated

```
python -B site/dossier.py --counts      # every count shown in the dossier, as JSON
python -B site/build_site.py            # writes site/*.html, including dossier.html
python -B site/build_site.py --check    # exit 1 if committed HTML is stale
```

The build stops when a ladder value no longer appears in its register, when the last exact cutoffs disagree with the frontier addendum's table, when an owner-named system has no entry in the attribution register, or when a cited repository file is missing. This guard fired after the rebase (LC18).

## Test results

- `python -B -m unittest discover -s site`: 16 tests, OK (10 existing, 6 new in `site/test_dossier.py`).
- `test_dossier.py` recounts FINDINGS.tsv, the conflicts register and the gaps registry with the standard `csv` module and compares them with the page; checks every ladder value against `beta3.csv`, `k_ladder.json` and BOUND_ZOO; checks the last exact cutoffs against the frontier addendum; includes a negative control (a changed AST422 row stops the build); and checks the status notice, the two new preprints, the title and the size limit.
- `python -B site/build_site.py --assemble <new dir>`: 9 HTML documents, all local references and current repository source links resolved.

## Findings

Eighteen rows, LC01 to LC18, in [`AUDIT_20261201_laneC.tsv`](AUDIT_20261201_laneC.tsv), with the header of `FINDINGS.tsv`. Seven are fixed, three accepted and eight open; the open ones are handoffs to the register owners or checks that need a browser or network access.

## Proposed CHANGELOG lines

- Published the current Erdős #142 Research Dossier at `/dossier.html`: status as of 1 December 2026 generated from the registers, the bounded-difference ladders for k = 3, 4 and 5, AI-era claims with the family of each check, and provenance for every contributing system, followed by the 30 November narrative. [Dossier](https://0thernes.github.io/erdos-142-atlas/dossier.html) · [Generator](../../site/dossier.py)
- Recorded Elsholtz and Roth's preprint arXiv:2611.40206v1 (k = 3 lower-bound constant below 2.17035 in natural logarithms) and Yang's arXiv:2611.39808v1 as `reported`; neither proof has been checked here.
- Typeset register mathematics on the Lean and certificate pages, which had printed raw TeX and ASCII. [Audit](AUDIT_20261201_laneC.md)
