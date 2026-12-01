# Replaying the source inventory

**Evidence label** `computer-assisted`. The benchmark fixes the input at Git revision `c124b52a874c2fb847cc4d2431135ea10fb74940`. Its 1,687 files contain 60,788,522 bytes. Repeated paths with identical content count as separate files. The inventory reads each distinct Git object once and retains its path aliases.

From the repository root, run the following commands using the publication dependencies for PDF and YAML support. The second command uses Git's tar exporter as an independent route to each file. Both commands operate on the recorded revision regardless of edits in the working tree.

```sh
python -B scripts/audit_inventory.py --ref c124b52 --documents --out-dir .tmp/inventory-replay
python -B scripts/check_audit_archive.py c124b52 .tmp/inventory-replay/AUDIT_INVENTORY.csv
```

### Timings on the Windows research host

Both implementations ran under CPython 3.12 in fresh processes on the same machine. The reader-only experiment traversed every file, took its SHA-256, and sorted the path, byte count and digest triples. The benchmark alternated the two implementations three times. The Python process peak includes the interpreter and excludes the Git subprocess.

| Measurement | Previous reader | Streaming reader |
| --- | ---: | ---: |
| Median read and hash time, three runs | 1.146 s | 0.759 s |
| Median process peak for read and hash | 143,441,920 bytes | 32,157,696 bytes |
| Full document audit, one run | 5.159 s | 5.195 s |
| Process peak for the full audit | 183,095,296 bytes | 67,559,424 bytes |

The two complete runs produced byte-identical inventory, document map, findings and review files. The single full-run times were within 0.04 s of each other. Three archived empty JSON outputs and a historical PDF text extraction with control bytes account for the four parser diagnostics. The failed runs and the extraction have been retained as evidence. [Cutoff 27 run history](../../lab/out/beta3_D27_attempts.md) · [Pollard manuscript transcription](../../mcode-lab/notes/pollard_codex_transcription.md)

### Checking the release manifests

At `ca28920`, both versions of `python scripts/make_manifest.py --check` verified the two committed manifests covering 1,725 files and 60,597,295 bytes. Five alternating timed pairs after one warm-up per implementation gave median wall times of 1.023 s with the earlier reader and 0.649 s with streaming. In separate runs, Python's `tracemalloc` measured peak allocations of 59.92 MiB and 2.72 MiB, respectively. These measurements cover Windows and Python 3.12 on this host. The memory figures exclude the Git subprocess.

The reader hashes each distinct Git object once in blocks of at most 1 MiB. Each tracked path, including each copy of a duplicate blob, still receives its own entry. The staged-tree regression covers a binary file crossing the block boundary, a duplicate, an empty file and a working copy edited after staging. [Verifier](../../scripts/make_manifest.py) · [Regression](../../lab/tests/test_release_manifests.py)
