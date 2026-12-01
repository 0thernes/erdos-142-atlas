# Reproducibility, checksums and authentication

## Reproducing

* **One command.** `just reproduce` runs `tables standard lab test verify halves crosscheck pack manifest`. Without `just`: `python scripts/gen_tables.py`, `python scripts/make_standard_docs.py`, `python -m unittest discover -s lab/tests`, then Table 3.
* **Pinned environment.** Python 3.12 (`.python-version`); `requirements.txt` pins with `==` and `requirements.lock` carries hashes (`pip install --require-hashes -r requirements.lock`); Lean toolchains are pinned by `lean-toolchain` files and `lake-manifest.json`; CI images are pinned (§3). The lab core uses the Python standard library only.
* **The papers.** `python papers/suite/build.py` rebuilds all five papers, their generated tables and figures (needs pandoc, XeLaTeX, graphviz and `papers/suite/requirements.txt`).
* **What cannot be reproduced from the repository alone**: the Eshkol and Moonlab runs (they need the Tsotchke toolchains; they are cross-checks, not primary evidence); SDP solver runs (the rational checks are exact, the solver path is not bit-for-bit); the verified SAT chain (`cake_lpr`, not run). Grok's $N=26$ run completed and its committed rational dual can be replayed with the standard-library verifier in Table 3.

## Checksums

Table 6: Manifests at this release. Each line is `sha256  path`; check with `sha256sum -c` in the stated directory.

| file | scope | entries | written by |
|---|---|---:|---|
| `MANIFEST.sha256` | tracked Git blobs except the two outer manifests | one per included path | `scripts/make_manifest.py` |
| `RELEASE_MANIFEST.sha256` | the release tree | as above | `scripts/make_manifest.py` |
| `data/MANIFEST.sha256` | generated tables and data | 29 | `scripts/make_standard_docs.py` |
| `grok-dossier/MANIFEST.sha256` | Grok dossier files | 20 | Grok seat |
| `grok-dossier/lab/MANIFEST.sha256` | Grok lab files and logs | 30 | Grok seat |

The artifact appendices of P1, P2, P4 and P5 identify their source commit. Release finalization can update the root manifests after those appendices have been assembled.

## Authentication and provenance

* **Commits.** Every commit is on `main`, authored as `0thernes <0_0@0thernes.art>`; the audit's identity check (A23) passes. Seat provenance is recorded per artifact and per commit message, not by Git identity.
* **Tags.** Releases are annotated tags (`v0.3.5` … `v{{version}}`) with GitHub Releases whose notes are taken from `CHANGELOG.md`. **The tags are not cryptographically signed.** Signing needs the owner's own key (owner action AX09); no agent creates or uses signing credentials.
* **Build provenance.** On a published release, the CI job `release hashes and attestation` writes `SHA256SUMS` for the papers in `papers/suite/` and the Astra edition in `white-paper/`, attests it with GitHub's build-provenance action (Sigstore-backed) and verifies the attestation with `gh attestation verify`. The attestation proves that GitHub Actions produced that checksum file from that commit; it does not prove the mathematics.
* **Archival identifiers.** No DOI, Zenodo deposit, Software Heritage identifier or trusted timestamp exists yet; all four need the owner (AX01–AX04). `.zenodo.json` and `CITATION.cff` carry the metadata, licence (Apache-2.0) and the owner's ORCID.
* **Licence.** The repository is Apache-2.0 (`LICENSE`, `NOTICE`, `REUSE.toml`); OEIS data stay CC BY-SA 4.0 and other third-party material keeps its own terms.
