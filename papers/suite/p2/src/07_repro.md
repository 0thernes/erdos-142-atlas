# Reproducibility, checksums and authentication

## Reproducing

* **One command.** `just reproduce` runs `tables standard lab test verify halves crosscheck pack manifest`. Without `just`: `python scripts/gen_tables.py`, `python scripts/make_standard_docs.py`, `python -m unittest discover -s lab/tests`, then Table 3.
* **Pinned environment.** Python 3.12 (`.python-version`); `requirements.txt` pins with `==` and `requirements.lock` carries hashes (`pip install --require-hashes -r requirements.lock`); Lean toolchains are pinned by `lean-toolchain` files and `lake-manifest.json`; CI images are pinned (§3). The lab core uses the Python standard library only.
* **The papers.** `python papers/suite/build.py` rebuilds all five papers, tables and figures using Pandoc, Graphviz, the Python dependencies in `papers/suite/requirements.txt` and either Tectonic or XeLaTeX with BibTeX.
* **External verification tools.** Replaying the Eshkol and Moonlab checks requires their toolchains. Replaying the 312 verified SAT proofs requires `cake_lpr`. The per-proof receipts are in `grok-dossier/lab/verified_sat/results.jsonl` (Table 3). SDP solver trajectories can vary across runs. The committed rational dual for Grok’s $N=26$ run can be checked exactly using the standard-library verifier in Table 3.

## Checksums

Two audit findings concern the replay itself. In the finite SAT driver a saved success belongs to one case, its formula and proof digests, and the checker binaries that processed it (ASTSATROW). A historical empty list of DRUP proof steps is serialized as one line feed. An earlier driver emitted zero bytes for $k=3$ and $N=4$, which stopped the replay at the digest check. The corrected driver recovered the archived formula, DRUP and LRAT digests for all 16 cases with no DRUP steps and four further controls. The CakeML checker accepted all 20 LRAT proofs. The separate archive check compares the identities and recorded verdicts of 312 receipts. [Replay driver and receipts](https://github.com/0thernes/erdos-142-atlas/tree/{{commit}}/grok-dossier/lab/verified_sat)

The historical errata script counted occurrences of the correct decimal for $27^{11}$ as replacements and used a finding's next-action field as its status (ASTERR27). The corrected script preserves the value $5{,}559{,}060{,}566{,}555{,}523$ and addresses the named fields. Applying the script twice to a copy provides a check that the second application makes no further edits. [Errata replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/scripts/apply_errata_2026-12-01.py)

Table 6 counts digest entries at the research-input revision on the title page. Comment lines are excluded. Run `python scripts/make_manifest.py --check` in the release checkout to compare both outer manifests with Git blobs. For an inner manifest, run `sha256sum -c MANIFEST.sha256` from its directory in a checkout with LF line endings.

| file | scope | entries | written by |
|---|---|---:|---|
| `MANIFEST.sha256` | tracked Git blobs except the two outer manifests | {{manifest_rows.tree}} | `scripts/make_manifest.py` |
| `RELEASE_MANIFEST.sha256` | the release tree | {{manifest_rows.release}} | `scripts/make_manifest.py` |
| `data/MANIFEST.sha256` | generated tables and data | {{manifest_rows.data}} | `scripts/make_standard_docs.py` |
| `grok-dossier/MANIFEST.sha256` | Grok dossier files | {{manifest_rows.dossier}} | Grok seat |
| `grok-dossier/lab/MANIFEST.sha256` | Grok lab files and logs | {{manifest_rows.lab}} | Grok seat |

The artifact appendices of P1, P2, P4 and P5 identify their source commit. Release finalization can update the root manifests after those appendices have been assembled.

## Authentication and provenance

* **Commits.** Every commit is on `main`, authored as `0thernes <0_0@0thernes.art>`; the audit's identity check (A23) passes. Seat provenance is recorded per artifact and per commit message, not by Git identity.
* **Tags.** Releases are annotated tags (`v0.3.5` … `v{{version}}`) with GitHub Releases whose notes are taken from `CHANGELOG.md`. **The tags are not cryptographically signed.** Signing needs the owner's own key (owner action AX09); no agent creates or uses signing credentials.
* **Build provenance.** On a published release, the CI job `release hashes and attestation` writes `SHA256SUMS` for the papers in `papers/suite/` and the Astra edition in `white-paper/`, attests it with GitHub's build-provenance action (Sigstore-backed) and verifies the attestation with `gh attestation verify`. The attestation proves that GitHub Actions produced that checksum file from that commit; it does not prove the mathematics.
* **Archival identifiers.** No DOI, Zenodo deposit, Software Heritage identifier or trusted timestamp exists yet; all four need the owner (AX01–AX04). `.zenodo.json` and `CITATION.cff` carry the metadata, licence (Apache-2.0) and the owner's ORCID.
* **Licence.** The repository is Apache-2.0 (`LICENSE`, `NOTICE`, `REUSE.toml`); OEIS data stay CC BY-SA 4.0 and other third-party material keeps its own terms.
