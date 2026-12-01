# White paper pack — canonical location (Z: drive)

This is the **canonical** white-paper pack. The canonical repository is:

`Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142`

`I:\White Papers\Erdos 142 Atlas` is a read-only mirror, not a build location. Rebuild
here, in Z:, and copy out only if an archive copy is wanted.

## Contents

| File | Role |
|---|---|
| `ERDOS_142_ATLAS.md` | the readable paper |
| `.html .pdf .txt` | rendered and plain-text exports |
| `.csv .json .xml .xsd .yaml .xlsx` | machine-readable registers and schema |
| `INDEX.md` | table of contents and format list |
| `MANIFEST.sha256` | SHA-256 of every pack file except itself |
| `CHANGELOG.md` | version history |
| `HARDENING_LOG.md` | build checks, limits, AI disclosure |
| `LINK_STATUS.tsv` | primary-source HTTP status |
| `ERDOS_142_ATLAS.zip` | the whole pack as one archive |
| `LICENSE`, `NOTICE` | distribution terms, source credits, and third-party exceptions |
| `README.md` | this file |

The repository's original work uses Apache-2.0 from v0.4.0. Sequence data taken from The Online Encyclopedia of Integer Sequences and adaptations retain CC BY-SA 4.0. The accompanying NOTICE identifies the data and other third-party materials. [OEIS](https://oeis.org/) · [OEIS End-User License Agreement](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement)

## Appendices

- **A–H:** hypotheses, programs, cross-model register, formalisation audit, myths, dedupe, self-model, sources.
- **I:** the Google AI search mine.
- **J:** the Tsotchke 27-repo fit matrix.
- **K:** the `β₃(D)` ladder (exact to 51; D=52 open).
- **L:** the `r₃/r_j` separation and the 1/62 density.
- **M:** round-2 Sherali–Adams and the five-tier hierarchy.
- **N:** the opposite-regime boundary table.
- **O:** complement triples at maximum sets.
- **P:** the Tsotchke bridge (five live results).
- **Q–T:** scientific review and errata, the broader donor inventory, contributor provenance, and the upper and lower proofs for the cutoff plateau.
- **U** compares the frontier results against primary benchmarks and records the evidence for each contributor’s work. [Complete appendix list](INDEX.md#appendices-in-this-edition)

## Rebuild

This is the working academic edition on `main`. To cite the exact files, record the Git commit that contains this directory and its `MANIFEST.sha256`. Different commits can share the version printed in `CITATION.cff`. The five-paper release has its own build revision and corrections. [Series erratum](https://github.com/0thernes/erdos-142-atlas/blob/main/papers/suite/ERRATA-v0.4.0.md)

From the repository root (Z:):

```powershell
python scripts/gen_tables.py
python scripts/build_white_paper.py
python scripts/verify_academic_pack.py . --require-zip
```

The builder renders the ten formats, assembles the ZIP, and verifies the staged edition. The structured files carry the findings and bounds from `FINDINGS.tsv` and `BOUND_ZOO.csv`. The verifier checks the main atlas and every appendix listed in `scripts/white_paper_sources.json`, including their citation destinations. It also verifies archive membership, file digests and distribution terms against this checkout. Use `--refresh-links` with the builder to collect fresh HTTP observations.
