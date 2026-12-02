# Hardening log — Erdős #142 atlas white paper 0.12.0

**Edition date:** 2026-12-02, from the release citation. The paper uses the canonical atlas, appendices, findings register and bounds register.

**Outputs:** 10 formats (`.md .html .pdf .txt .csv .json .xml .xsd .yaml .xlsx`),
`INDEX.md`, `MANIFEST.sha256`, `CHANGELOG.md`, `HARDENING_LOG.md`,
`LINK_STATUS.tsv`, and `ERDOS_142_ATLAS.zip`.

**Checks:**
- The builder refuses broken local links in the source chapters.
- The verifier compares the edition metadata, abstract, chapters, citation targets and registers with the identified research inputs. The Markdown and index give the Git revision for pinned editions.
- The PDF is typeset locally by the builder; the text formats preserve the same source.
- The verifier compares every uncompressed ZIP member with the corresponding file. The inner manifest hashes all other files in the pack.

**Known limits (kept, not hidden):**
- Not peer reviewed. No human has checked every argument.
- Erdős #142 remains open: no asymptotic formula, order of magnitude, or exponent
  limit is proved.
- The three-term cutoff density is known exactly through 51. At cutoff 52 the certified interval [14/65, 11/48] leaves its exact value open.
- The r_3/r_65 density form depends on Raghavan's unrefereed 1/6 preprint.
- The Lee–Yang fit describes a finite power law for N ≤ 24. A phase-transition interpretation remains unproved.
- The annealer baseline is a heuristic and misses N=36,37.

**AI disclosure:** Alexander S. Donahue directed the collaboration. The cited contributions include
exposition, formal proofs, computations, certificates and independent reviews.
