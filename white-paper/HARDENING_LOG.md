# Hardening log - Erdos #142 atlas white paper 0.3.6

**Build:** 2026-12-01, from the live registers (`FINDINGS.tsv`, `BOUND_ZOO.csv`,
`ZONES.csv`, `PORTALS.csv`) and the canonical Markdown sources.

**Outputs:** 10 formats (`.md .html .pdf .txt .csv .json .xml .xsd .yaml .xlsx`),
`INDEX.md`, `MANIFEST.sha256`, `CHANGELOG.md`, `HARDENING_LOG.md`,
`LINK_STATUS.tsv`, and `ERDOS_142_ATLAS.zip`.

**Checks:**
- The builder refuses broken local links in the source chapters.
- The pack is regenerated from the registers, not hand-edited.
- The PDF is typeset locally by the builder; the text formats preserve the same source.
- The inner manifest hashes every pack file except itself.

**Known limits (kept, not hidden):**
- Not peer reviewed. No human has checked every argument.
- Erdős #142 remains open: no asymptotic formula, order of magnitude, or exponent
  limit is proved.
- The exact cutoff range reaches D=51. The extremal density at 52 was unresolved in the signed-off research snapshot.
- The r_3/r_65 density form depends on Raghavan's unrefereed 1/6 preprint.
- The Lee-Yang fit is a finite power law over N<=24, not a phase-transition proof.
- The annealer baseline is a heuristic and misses N=36,37.

**AI disclosure:** OpenCode Go - GLM 5.3 Abliterated Max drafted the text, tables
and computations under the owner's direction; the cited seats contributed reports.
