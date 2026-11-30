# Three checks on the Erdős #142 audit

**30 November 2026.** The workspace and public repository changed while contributors were working. The catalog preserves the opening tree at e403bc5 and a second, byte-for-byte snapshot at c7ae6b7. The subsequent mathematical addenda below have their own checkers. [Opening corpus audit](../lab/astra_audit/README.md) · [c7ae6b7 public tree](https://github.com/0thernes/erdos-142-atlas/tree/c7ae6b7d559807280ff162b129d5b2ea4b0796d8)

## Which material did the physical audit reach?

**CC1 · concern · verified · accepted.** At 14:58:22–14:58:24 UTC the second snapshot visited every directory under the working repository and both owner-provided reference collections. The capture retained all per-file bytes, including ignored and untracked files, and recorded no read exceptions or detectable within-read changes. Git blob entries designate the pinned commit. Counts overlap across corpora.

| Scope | Files | Bytes | Decoded lines on physical files | Unicode code points | o200k_base tokens |
|---|---:|---:|---:|---:|---:|
| Working repository, excluding .git | 1,012 | 54,657,676 | 279,416 | 25,910,100 | 9,521,725 |
| Physical .git files | 1,461 | 34,524,497 | 1,050 | 50,250 | 17,744 |
| Public commit | 846 | 42,710,123 | 251,744 | 23,340,465 | 8,672,497 |
| White Papers | 176 | 16,344,368 | 86,162 | 6,681,029 | 1,821,329 |
| Repo Checklist | 212 | 7,027,808 | 66,484 | 4,452,055 | 1,118,192 |

The private catalog contains 3,707 top-level file entries and 2,887 additional archive-member, decompression and PDF-page entries. All 452 physical directories were visited. The 942 working text files round-trip through the token and line index. Among the 70 other working files were 12 PDFs, nine rendered images, nine compressed containers and 40 binaries. The physical Git store was reconstructed in isolation. Strict checks passed on 1,442 logical objects, comprising 1,053 blobs, 330 trees and 59 commits. Local-main comparison identified 596 byte-identical files, 241 differences solely from newline normalization, nine further byte differences and 166 working-only paths.

The two zero-byte historical JSON files for cutoffs 19 and 20 account for the four syntax diagnostics across the working and public versions. Their logs record failed jobs. The known plateau has a separate successful certificate. The 11 ragged-table observations are retained in the private catalog. An inventory of Windows named streams examined 3,313 file and directory paths and found zero additional streams. The snapshot SHA-256 is f3e600fd2139ea49e56de627e1ebf0581344a8c60318fd0fc3d306bf94af7415. The full raw index includes the owner's historic Git store and private document libraries, so the public project carries aggregate counts and reproduction code. [Capture and reading tools](../lab/astra_audit/README.md)

## What determines a relaxation's failure?

**CC2 · problem · computer-assisted · accepted.** Write F for the full first linear lift of the interval three-term progression constraints, and G for its strengthening with a positive semidefinite augmented moment matrix. The linear optimum is 4N/7 for all N≥11. The semidefinite density tends to one half. The integral optimum has density tending to zero. These results quantify what each relaxation can distinguish.

At N=15 the first strict separation has a finite witness: putting S=∑x_i and Q=∑Y_ij (including both orders and the diagonal), a rational sum of valid lifted inequalities gives 2Q−9S≤68. Positive semidefiniteness gives S²≤Q, hence S≤17/2, whereas F(15)=60/7. For N≤14 exact positive moment witnesses attain F. Seven consecutive upper bounds and restriction to disjoint blocks give G(N)<F(N) at all N≥15. The value 17/2 is an upper bound on G(15). The sharp value of G(N) for arbitrary finite N remains a separate problem. [Semidefinite windows](astra-psd-windows.md) · [Exact finite certificates](../lab/astra_psd_onset/README.md) · [Linear lift and earlier numerical literature](astra-full-sa.md)

## What does an exact finite upper certificate prove?

**CC5 · gap · computer-assisted · fixed.** Grok's historical run discarded its temporary proof traces. This audit regenerated every one of the 312 nontrivial traces and matched their original SHA-256 values. The independent drat-trim verifier accepted all 312. There are 296 nonempty proofs, a total of 66,721,254 recorded proof lines, and 16 cases where the input itself yields a contradiction by unit propagation. Fourteen other thresholds exceed N. Combined with the directly checked witnesses this replicates all 326 finite values in Grok's four registers. It adds verification evidence for earlier results. [Per-case byte, proof and transcript digests](../lab/astra_audit/trace-replay.tsv) · [Replay an individual proof](../lab/astra_audit/verify_grok_proof.py) · [Original generator and environment](../grok-dossier/lab/README.md)

The private archive retains the compressed proofs and verifier logs. For an individual large case, run `python -B lab/astra_audit/verify_grok_proof.py 5 102 PATH/trace.drup.gz --checker PATH/drat-trim`. For a small case, pass the small-case archive as in `python -B lab/astra_audit/verify_grok_proof.py 3 32 PATH/upper-replay.zip --checker PATH/drat-trim`. The public replay tool independently builds the input formula and checks both historical digests before invoking the verifier. The run used the previously pinned checker source at commit 2e3b2dc0ecf938addbd779d42877b6ed69d9a985. [Verifier source](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/drat-trim.c)

**CC3 · concern · computer-assisted · accepted.** Each extremal value needs a set of the reported cardinality and a proof excluding any larger set. All 326 Grok witnesses passed a direct test for forbidden progressions. Of the 326 excluded thresholds, 14 exceed N outright. An independent implementation matched the remaining 312 input hashes, including every one of the 111,333 progression clauses and 344,624 auxiliary counter clauses. A proof in both directions relates the satisfiability of each formula to its mathematical meaning. [Encoding proof, hashes and reproducible test](../lab/astra_audit/encoding-proof.md)

**CC4 · issue · verified · fixed.** The deduplication export retains each authored conflict as entered, including resolved, refuted and open entries. These register rows have different semantics from graph edges between identified claims. A targeted regression permits matching records from independent ingestion paths to merge when statement, specific source identity and other semantic fields agree. Generic or missing evidence preserves row identity. Different normalization, witnesses, hypotheses, statuses or contrary claims survive the merge. [Claim graph](../lab/out/dedupe.json) · [Regression tests](../lab/tests/test_audit_dedupe.py)

The earlier cycle bounds, the all-N semidefinite inequality and the finite threshold all concern auxiliary problems. The relative asymptotic for the original fixed-k extremal function remains open. [Problem statement](https://www.erdosproblems.com/142)
