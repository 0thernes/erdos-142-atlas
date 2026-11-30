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
| `README.md` | this file |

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

## Rebuild

From the repository root (Z:):

```powershell
python scripts/gen_tables.py
python scripts/build_white_paper.py
python scripts/finalize_white_paper.py
```

`build_white_paper.py` rejects broken local links in the source chapters. The pack is
built from the live registers (`FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`,
`PORTALS.csv`), not hand-edited.
