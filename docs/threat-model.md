# Threat model for the Erdős #142 atlas

This is a research artefact with no server, no user data and no secrets. The realistic
failure modes are epistemic, not technical.

## Assets

| Asset | Why it matters |
|---|---|
| The claim registers | They are the atlas's product. A wrong row propagates into the white paper and into any downstream citation. |
| The certificate chains | A certificate is the only thing that makes an exact value checkable. |
| The provenance of every source | Tier and provenance distinguish a verified claim from a plausible one. |
| The white-paper pack | It is the public face; a stale or divergent copy misleads readers. |

## Threats

| Threat | Likelihood | Impact | Mitigation in place |
|---|---|---|---|
| A model-generated number enters the register as verified | high | high | tier discipline; evals/ schema and citation-integrity checks; the lower label wins on conflict |
| A certificate proves something other than what it is cited for | medium | high | certificate scope is stated with every claim; independent re-implementation as the oracle |
| A stale copy of the pack or the registers is published | medium | medium | the pack is generated from the live registers; make_manifest.py hashes committed content |
| Two seats compute the same object differently and both are believed | medium | high | cross-validation and the conflict rows; disagreements are kept, not smoothed |
| A superseded frontier number survives in new prose | high | medium | SOURCES.md dates and tiers; MYTHS.md records the misreadings |
| An unrefereed 2026 preprint is treated as established | medium | high | paper-only and reported labels; the registry's own status is quoted |
| Someone edits another seat's file | low | medium | the merge protocol forbids it; seats write reports and conflicts instead |

## Out of scope

No authentication, no network service, no personal data, no secrets, no supply chain
beyond the Python standard library. The repository is a static, read-only research
artefact.

## What is deliberately not done

- No auto-retirement of solved claims. Retirement is a human decision recorded with a
  citation (FINDINGS C06).
- No smoothing of conflicts. seats/CONFLICTS.tsv keeps both sides.
- No claim promotion on the strength of a single model's summary.
