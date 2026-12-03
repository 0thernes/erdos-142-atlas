# Operations for the Erdős #142 atlas

## Everyday commands

    python scripts/gen_tables.py          # regenerate the four registers
    python lab/analysis.py                # run the lab; regenerate lab/out/
    python -m unittest discover -s lab/tests
    python scripts/build_white_paper.py   # rebuild the white-paper pack
    python scripts/make_standard_docs.py  # regenerate the standard document set
    python scripts/make_manifest.py       # refresh the two SHA-256 manifests
    pwsh scripts/Audit-Repo.ps1 -Path .   # Build Standard audit (report only)

## Data, backups and offsite mirror

- **Source of truth:** the git repository. The registers are generated; the generator is
  the input.
- **Derived data:** lab/out/, white-paper/ and outputs/ are regenerated, never edited by
  hand.
- **Checksums:** MANIFEST.sha256 and RELEASE_MANIFEST.sha256 hash the committed
  (LF-normalized) content, so they verify on a fresh clone. data/MANIFEST.sha256 covers
  the tracked data files.
- **Offsite mirror:** the GitHub remote 0thernes/erdos-142-atlas is the offsite mirror
  of this bundle; the white-paper bundle is also mirrored as a release bundle so the pack
  can be fetched without the tree.
- **Backups:** git history plus the release bundles. Nothing is stored only in a working
  directory.

## Recovery

- Lost register: python scripts/gen_tables.py
- Lost lab outputs: python lab/analysis.py
- Divergent manifest: python scripts/make_manifest.py
- Wrong claim: fix the generator or the seat report, regenerate, re-run the merge passes.
  Never hand-edit a register.
