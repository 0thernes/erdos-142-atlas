# Sherali–Adams bounds for arithmetic progressions

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington

These working papers study a relaxation of the problem of selecting a large set with no arithmetic progression. The relaxation can have positive limiting density even when the density of the largest progression-free set tends to zero. The papers give no asymptotic formula for the integer extremum in [Erdős #142](https://www.erdosproblems.com/142).

## Which revision to read

The two longer papers share a title and a date. Start with **ProgressionFrontier** for the narrower round-three interval. The earlier versions remain available to reconstruct the argument. All three manuscripts are dated 11 December 2026. The suite was recovered on 15 December as forensic audit item U7.

| Working paper | Scope | Companion source |
|---|---|---|
| [ProgressionFrontier · 16 pages](ProgressionFrontier.pdf) | Round-three interval $[9536/24749,7776/20165]$ for triples. Cyclic computations through prime 73. | [TeX](ProgressionFrontier.tex) · [Lean](ProgressionFrontier.lean) |
| [ProgressionBounds · 14 pages](ProgressionBounds.pdf) | Earlier interval $[952/2475,6192/16057]$. Finite groups and cyclic computations through prime 53. | [TeX](ProgressionBounds.tex) · [Lean](ProgressionBounds.lean) |
| [IntervalSA · 8 pages](IntervalSA.pdf) | Rounds two and three on intervals. The opening section specifies which moments and lifted inequalities define each round. | [TeX](IntervalSA.tex) · [Lean](IntervalBounds.lean) |

## Evidence and limits

**Proof-checked · gap.** The four standalone files compiled locally with [Lean 4.35.0](lean-toolchain) on 20 December 2026. The source comments and manuscripts describe an earlier stage of the work. The replay produced 5, 14, 26 and 31 dependency reports in the order below. [FiveThirteenths](FiveThirteenths.lean) is a separate supporting calculation. The Lean files prove scaled arithmetic and implications under their stated hypotheses.

**Computer-assisted · gap.** The finite programs check certificates and case data. Their inputs and several tables are shared. The written derivation of the grids, averaging argument, transfer to groups, coverage of arrangements and orbit enumeration require separate scrutiny. Compilation alone cannot establish those steps. These papers are unrefereed.

## Reproduce the checks

From this directory with Elan and Node.js installed, stop on the first failed command.

~~~sh
set -e
lean --version
lean FiveThirteenths.lean
lean IntervalBounds.lean
lean ProgressionBounds.lean
lean ProgressionFrontier.lean
~~~

Use the programs for the same revision as the paper. Run all three programs in a row. The cross-check compares the data used by the other two programs.

| Edition | Interval checks | Further checks | Cross-check |
|---|---|---|---|
| ProgressionFrontier | [RatioFrontier](RatioFrontier.mjs) | [PrimeCycles73](PrimeCycles73.mjs) | [CheckFrontier](CheckFrontier.mjs) |
| ProgressionBounds | [SixRatios](SixRatios.mjs) | [PrimeCycles](PrimeCycles.mjs) | [CheckSources](CheckSources.mjs) |
| IntervalSA | [VerifySA3](VerifySA3.mjs) | [VerifyDual](VerifyDual.mjs) | [AuditInterval](AuditInterval.mjs) |

~~~sh
set -e
node RatioFrontier.mjs
node PrimeCycles73.mjs
node CheckFrontier.mjs
node SixRatios.mjs
node PrimeCycles.mjs
node CheckSources.mjs
node VerifySA3.mjs
node VerifyDual.mjs
node AuditInterval.mjs
~~~

The recorded Node.js 25.8.2 replay passed all nine commands. The three cross-checks reported 66 rows in ProgressionFrontier, 55 in ProgressionBounds and 45 in IntervalSA. CheckFrontier also checked 2,545,856 lifted inequalities and 74,189,648 atoms. These finite counts do not establish the analytic passages in the papers.

## Rebuild the PDFs

From the Atlas root, with Python 3.12 and Tectonic 0.17.0, choose a fresh output directory.

~~~sh
python -I -B scripts/render_lab_papers.py paper-output
~~~

The [renderer](../../scripts/render_lab_papers.py) checks each source digest after LF normalization. It adjusts a page height in ProgressionBounds and a line break in ProgressionFrontier in temporary copies. It also renders the [two Remark 6.7 papers](../remark67/README.md). Compare the committed files with the root [SHA-256 inventory](../../MANIFEST.sha256). Fonts, TeX packages and engine versions can affect a rebuild. OpenAI Codex assisted with the replay, typesetting and documentation.
