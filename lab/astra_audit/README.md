# Whole-workspace evidence review, November 30, 2026

The first pass froze the Z: research directory while its active local and remote main both pointed to `e403bc5cac0535059c1ea4227bd1a0e069726e7e`. Collection ran from 14:14:50 to 14:14:55 UTC. Each file was read as bytes. The collector checked its size and modification time before and after reading. The resulting hashes make the captured contents identifiable after concurrent edits. This was a sequential filesystem capture, so files may represent slightly different instants.

The strongest mathematical corrections and their line references are in the [claim review](../../seats/astra-claim-review.md). The [diagonal-limit note](../../seats/astra-diagonal-limits.md) addresses the order of the two asymptotic variables. The [companion white paper](../../seats/astra-audit-white-paper/white-paper.pdf) develops the finite certificates and their implications. The [localized certificate](../astra_multilag/README.md) improves the earlier all-scalar result. Attribution follows the source artifact in each case.

## What was read

| Corpus, physical files except where indicated | Files | Bytes | Text lines | Unicode code points | Tokens |
|---|---:|---:|---:|---:|---:|
| Z: working files, including ignored builds and untracked drafts | 905 | 40,471,850 | 239,704 | 21,090,593 | 7,247,837 |
| Physical Git internals, counted separately | 1,145 | 23,266,826 | 1,015 | 43,052 | 14,603 |
| Every payload in the pinned main tree | 574 | 17,474,383 | 159,055 | 6,710,983 | 2,438,564 |
| I: White Papers, including older versions | 151 | 15,394,108 | 80,032 | 6,144,476 | 1,665,665 |
| I: Repo Checklist, including earlier templates | 212 | 7,027,808 | 66,484 | 4,452,055 | 1,118,192 |

The three physical trees contained 440 visited directories including their roots. Of these, 101 were workspace directories outside Git and 279 were Git directories. There were zero traversal exceptions, link skips or per-file changes detected during reading. The local/main join found 417 byte-identical working files, 152 differing only by CRLF conversion, five with other content changes, and 331 working files absent from the pinned main tree. Every main path was present locally. Across the 905 working paths, 83 identical-byte groups accounted for 125 additional copies. A copy remains addressable by its original path.

| Workspace family | Physical files | Principal material and audit question |
|---|---:|---|
| Root | 56 | Atlas, sources, hypothesis and bound registers, root PDF and research packet. Which direction and quantifier does each bound use? |
| .cursor / .github | 1 / 4 | Editor instructions and workflows. What gets run, and which conclusions follow from CI? |
| docs | 3 | Methods, glossary and architecture. Where do descriptions overstate the implementation? |
| erdos142-codex-computation | 6 | Exact finite-range and constraint-family replays. Do witnesses and upper potentials meet? |
| erdos142-opus-computation | 310 | Search code, witnesses, solver logs and new plateau data. Is the input encoding independently checked? |
| grok-dossier | 45 | SAT witnesses, game variants and white paper. Are finite and limiting densities distinguished? |
| lab | 68 | Atlas analysis, merged claims, generated results, finite certificates and tests. Do the data structures retain counterexamples? |
| lean | 13 | Source and compiled outputs. Which theorem and hypotheses does an artifact certify? |
| mcode-lab | 34 | Local densities, cyclic variants and finite boundaries. Which periodicity and endpoint convention is used? |
| neon4-dossier | 116 | Rust, Python, Lean, numeric tables and figures. Is a feasible point being promoted to an optimum? |
| opus-dossier | 60 | Literature captures, formalizations, papers and later rounds. What has a source versus an independent replay? |
| reports / research_notes | 1 / 166 | Draft synthesis, long-form notes, claim, conflict, and null-search registers. Where do successive copies preserve a stale assertion? |
| scripts / seats | 3 / 19 | Generators, role reports and synthesis notes. Can new decisions survive regeneration? |

Of the working files, 853 were losslessly decoded as text. The other 52 comprised nine PDFs, four images, eight compressed containers and 31 binary artifacts. The raw bytes of all 52 were hashed. All four PNGs were decoded to pixel buffers; pixel hashes, sizes and modes were recorded. Executables, symbol files and Lean compiled objects have binary evidence rather than prose readings.

The physical totals above omit derived entries. In the workspace the reader added 124 archive-member or decompressed records and 332 extracted PDF page records, including 320 pages of standalone PDFs and 12 repeated inside the research packet. Across the working tree, pinned tree and both reference collections, 2,650 embedded or page records supplement the 2,987 file records. The same article may occur as a physical PDF, an archive member, or a main blob. None of these totals counts independent articles or replications.

## What each level of review establishes

A subsequent Windows stream enumeration checked all 2,853 original physical file and directory paths, including both reference libraries and Git. It found zero additional named data streams and zero enumeration errors. The default data stream is the byte content already captured.

1. **Bytes and text.** SHA-256 identifies original files. The text decoder retains the BOM, CRLF and embedded NULs where present. Its round trip reproduces the original bytes. Each Unicode code point contributes to the per-body frequency table. Python `splitlines(keepends=True)` defines a line, so text-layer line breaks in PDFs can differ from printed lines.
2. **Tokens.** The local index uses the named `o200k_base` tokenizer on the entire decoded text of each entry. It re-decodes every token sequence to the original UTF-8 text. The database stores the token IDs as compressed little-endian uint32 values. Tokens depend on the vocabulary chosen. Source-language symbols, Lean proof terms and PDF glyphs have different semantics.
3. **Structure.** Every decoded line has a character offset, length and lexical flags. The reader indexed declaration names and headings in the catalog, parsed Python syntax, JSON, JSONL, CSV/TSV and XML-family data, opened Office containers, and extracted every PDF page text layer. It found two zero-byte historical JSON results at D=19 and D=20. Both associated logs end in `MemoryError`. Later witnesses and upper certificates establish the plateau. A missing run does not record density zero. Eight ragged-table observations in copies of the checklist were retained.
4. **Meaning.** The claim review gives proofs and counterexamples on selected claims, including a full one-round Sherali–Adams certificate at seven sites, a finite-boundary counterexample, the cyclic period exception, and an independently checked imported potential. File-level indexes, syntax parses and token counts establish coverage. They alone cannot certify the thousands of mathematical assertions in these materials. Inspection of a binary, PDF page or solver log also has different evidentiary value from rerunning its mathematical verifier.
5. **Local vs public.** The two I: folders are reporting and repository-building references. Their contents, historical Git objects, and independent unpublished working drafts are preserved in the local capture. Neither reference collection supplies a mathematical bound. The source table in the paper identifies the relevant research papers and replays.

The independent GLM inventory used a different snapshot and intentionally skipped such directories as `.git`, `.lake`, and `__pycache__`. Its headline count and this table answer different coverage questions. The complete private path-level catalog includes byte hashes, processing type, line and token counts, a heading/declaration outline, and the comparison to main. Raw bytes remain available by digest for independent re-examination. Five candidate repository-relative links were absent in the pinned public tree, four in the corresponding working copy. The check covers simple Markdown inline paths; candidates include quoted references and external-repository examples.

## Reproduction and evidence

The frozen Git store was reconstructed and independently read a second time. Strict fsck and pack verification passed. Recomputing Git object IDs from their type, size, and bytes covered 821 blobs, 258 trees and 47 commits (1,126 distinct objects, 38,595,655 bytes). The private object inventory includes 60 objects unreachable from every saved reference and reflog. A dangling tip can have unreachable descendants. The 11 dangling roots reported by default fsck are compatible with the 60-object count. Pruned and remote-only history falls outside this capture.

Visual inspection of the original four PNGs found six roots outside one complex-plane viewport, an arrow at 1,000 labeled as 211, and a plot legend that asserts a relaxation equality contradicted by its own plotted values at four and five sites. The original assets and their raw records are retained. [Figure errata](figures/README.md)

From the repository root with Python 3.12, Pillow, PyMuPDF and tiktoken installed, choose an output directory outside every source tree. Use the remote main commit hash of interest for `--revision`. For the original run the snapshot directory was a sibling of the research repo on Z:.

```text
python -B lab/astra_audit/capture.py . OUT --revision COMMIT --reference white "I:/White Papers" --reference checklist "I:/All GH Repos/Repo Checklist"
python -B lab/astra_audit/index_snapshot.py OUT --database reviewed.sqlite
python -B lab/astra_audit/catalog.py OUT
python -B lab/astra_audit/read_entry.py OUT/reviewed.sqlite main ATLAS.md --lines 69 88 --tokens 1 30
python -B lab/astra_audit/check_diagonal.py
python -B lab/astra_audit/check_review.py
```

The local `snapshot.json` SHA-256 is `685742e403f30882d7cbccb7e595a7a3c764b53d7018d884f4e807b94ba63653`. The `file-catalog.tsv` hash is `c6283b2ddb384f4536e16158b6235326375441d9f90cc52b3e3957f6bfd6518d`. The `reviewed.sqlite` hash is `27f1e071189c134b0ab3e24c20f70e534991819d92c1d4453a69a500f099174d`. SQLite integrity checking returned `ok`. At this snapshot direct digit checks covered 4,032 greedy cases, 7,311 small masks and 84 exact extrema in the separate proof experiment run against the diagonal note. These tests accompany the proof and carry no numerical extrapolation.
