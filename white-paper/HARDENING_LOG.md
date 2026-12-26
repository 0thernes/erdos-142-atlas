# Hardening log — Erdős #142 atlas white paper 0.28.0

**Edition date:** 2026-12-26, from the release citation. The paper uses the canonical atlas, appendices, findings register and bounds register.

**Outputs:** 10 formats (`.md .html .pdf .txt .csv .json .xml .xsd .yaml .xlsx`),
`INDEX.md`, `MANIFEST.sha256`, `CHANGELOG.md`, `HARDENING_LOG.md`,
`LINK_STATUS.tsv`, `README.md`, `LICENSE` and `NOTICE`.

**Checks:**
- The builder refuses broken local links in the source chapters.
- The verifier compares the edition metadata, abstract, chapters, citation targets and registers with the identified research inputs. The Markdown and index give the Git revision for pinned editions.
- The PDF is typeset locally by the builder; the text formats preserve the same source.
- The inner manifest covers every other file in this edition. The verifier checks each digest and compares the guide, licence and attribution with the recorded source.

**Known limits (kept, not hidden):**
- Not peer reviewed. No human has checked every argument.
- Erdős #142 remains open: no asymptotic formula, order of magnitude, or exponent
  limit is proved.
- The three-term cutoff density is known exactly through 84 (`β_3(52..64)=14/65`, `β_3(65..68)=14/69`, `β_3(69..84)=1/5`); the next open cutoffs are `D=85` (k=3), `D=35` (k=4), narrowing `[5/9, 3/5]` at `D=25..26` (k=5), and `D=11` (`[13/20, 15/23]`, k=6).
- The r_3/r_65 density form depends on Raghavan's unrefereed 1/6 preprint; fixed-level Lasserre/SDP blindness (`Q7`) and `r_3(212) ∈ {43, 44}` (`Q12`) remain open.
- The Lee–Yang fit describes a finite power law for N ≤ 24. A phase-transition interpretation remains unproved.
- The annealer baseline is a heuristic and misses N=36,37.

**AI disclosure:** Alexander Stephen Donahue directed the collaboration. The cited contributions include
exposition, formal proofs, computations, certificates and independent reviews.
