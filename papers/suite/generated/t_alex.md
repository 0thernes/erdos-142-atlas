Table: Actions only the owner can take. Source: `grok-dossier/alex_only.tsv`.

| id | action | why only the owner |
|---|---|---|
| AX01 | DOI and Zenodo deposit for v0.4.0 and the five-paper suite (metadata ready in .zenodo.json) | needs Alex's Zenodo account |
| AX02 | Software Heritage SWHID for the release | needs Alex to trigger archival or approve it |
| AX03 | ORCID works entry linking the release (the ORCID iD 0009-0006-8168-9648 is now in CITATION.cff) | needs Alex's ORCID login |
| AX04 | OpenTimestamps or other trusted timestamp of the release manifest | Alex's choice of service |
| AX06 | Human expert review and arXiv endorsement | needs a human reviewer |
| AX07 | Email to Raghavan about Theorem 1.4 / Kiral note (GR12) | draft exists, unsent; sending needs Alex's explicit approval |
| AX08 | Keep or remove the release copies on I: written by the Astra lane (OI12); the canonical-paper choice is made (P1 of papers/suite, OI09) | owner decision |
| AX09 | Cryptographically signed release tags (GPG or SSH signing of v0.4.0 and later tags) | needs Alex's own signing key; agents never create or use signing credentials. Tags are annotated and unsigned; the release workflow attests SHA256SUMS with GitHub build provenance instead |
