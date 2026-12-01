# Corrections to the v0.4.0 five-paper series

These corrections apply to edition 3.0 of P1 and its four companion papers. The published Markdown and PDFs are preserved at the release tag. The edition identifies the repository state from which its inputs were taken. [Build commit](https://github.com/0thernes/erdos-142-atlas/tree/0849561200d05c8f36f3b224404ab837e8d3c9a3) · [Tagged edition](https://github.com/0thernes/erdos-142-atlas/tree/0e22b634b8d5fb537169c174ad95725936da0a39/papers/suite)

The later rendering on `main` prints input revision `26b0d9c9ea289b523b9a45eb59c049e4508c2c12` across all five volumes. Its page counts and checksums are recorded in the series guide. The checksum comparisons and page counts below describe the tagged edition. [Series guide](README.md)

The [frontier addendum](FRONTIER-ADDENDUM.md) updates P1's record and novelty tables with the later computations, corrects the extent of the deposited cyclic sweep, and gives the evidence for the comparison of extremal quantum-walk defects.

## P1 Tables 4–5 and P2 §7.1 — the completed 26-site certificate

**Evidence label `computer-assisted`.** P1 Theorem 5.13 incorporates the 26-site rational dual. Table 4 still reports the older 25-site bound and Table 5 ends at 25. P2 §7.1 lists the 26-site run among unfinished jobs. The certificate was already in the build commit. The missing Table 5 row is

| Sites | Certified upper bound on U(N) | Bound per site, exact | Per site rounded upward to six places | Nonzero dual terms |
|---:|---:|---:|---:|---:|
| 26 | 123372457/10000000 | 123372457/260000000 = 0.47450945 | 0.474510 | 1,023 |

The Table 4 limiting upper bound follows by subadditivity. The older per-site bound 118697327/250000000 = 0.474789308 also holds. The exact optimum of this relaxation in the limit remains open. Its objective bounds a relaxation of progression avoidance. Replaying the certificate requires only the standard Python library. [Rational dual](../../grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N26.json) · [Integer verifier](../../neon4-dossier/lab/verify_sa_round2_certs.py)

In the proof of Theorem 5.13, read the 24-site fraction as **57044927/(5 × 10⁶)**. Read the three fractions in Proposition 5.14 with the entire **5 × 10¹⁵** in each denominator. The exact certificates specify these denominators. [24-site dual](../../grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N24.json) · [Order-two moment bounds](../../lab/astra_lasserre2/README.md)

## P1 Proposition 5.16 — the range and proof at N = 2k

**Evidence label `derived`.** The proposition applies to integers **k ≥ 3**. Its final case, rₖ(2k) = 2k − 2, has a proof for every such k. The two disjoint consecutive k-site blocks force at least two deletions. Removing sites k and k + 1 meets every consecutive k-site interval and both step-two progressions, one in each parity class. A progression with step at least three requires a span of at least 3(k − 1), which exceeds 2k − 1. Thus two deletions suffice. The source also counts all maximizers, with reflections counted separately. The independent finite replay checked 2,544 interval/length pairs and 99 archived values. [Existing proof and scope](../../seats/astra-short-intervals.md) · [Finite checker](../../lab/astra_boundary/check.py)

## P1 Proposition 5.21 — the modulus-five interval

**Evidence labels `derived` and `computer-assisted`.** The local incidence argument gives an upper bound of 49 and its explicit witness gives a lower bound of 42. The sharper interval known at publication is **[42, 44]**. Under the odd-modulus coordinate change, a feasible affine set contains at most three points on any line and embeds in projective three-space over the field with five elements. Edel and Landjev proved an upper bound of 44 for such projective sets. Their 44-point examples also have plane sections of size two. Taking one such plane at infinity leaves 42 affine points. Which of 42, 43 and 44 is optimal remains open in the cited analysis. [Edel and Landjev, *On multiple caps in finite projective spaces*](https://doi.org/10.1007/s10623-010-9398-4) · [Projective-to-affine argument](../../lab/astra_heisenberg/five.md) · [Exact spectrum replay](../../lab/astra_heisenberg/published_spectra.py)

## P1 §9, P2 §7 and Appendix A — which commit verifies each digest

**Evidence label `verified`.** The 61 appendix entries describe Git blob bytes at build commit `0849561200d05c8f36f3b224404ab837e8d3c9a3`. All 61 reproduce there. All five PDFs match their tagged bytes. The 61 digests are also visible in the four PDFs that have an Appendix A. P3 is the navigator and has no digest appendix.

| Volume | Digest entries | PDF pages |
|---|---:|---:|
| P1 · Main white paper | 18 | 26 |
| P2 · Methods | 23 | 11 |
| P3 · Navigator | 0 | 8 |
| P4 · Atlas | 12 | 15 |
| P5 · Open problems | 8 | 11 |

At the release commit `0e22b634b8d5fb537169c174ad95725936da0a39`, **59 of the 61** still match. The two exceptions are P2's `MANIFEST.sha256` and `RELEASE_MANIFEST.sha256`. Both changed during release finalization. Each outer manifest omits itself and the other outer manifest. The tagged root manifest contains 1,491 entries. P1 §9 also names a root `MANIFEST.json`. The two outer manifests in the tag are the SHA-256 text files named above. [Source manifests and their exclusions](../../scripts/make_manifest.py) · [Tagged root manifest](https://github.com/0thernes/erdos-142-atlas/blob/0e22b634b8d5fb537169c174ad95725936da0a39/MANIFEST.sha256)

For the historical comparison below, run these commands in a checkout containing the tagged papers and their corrected verifier. In the current working edition the same default verification uses the source revision declared by those papers. The PDF check uses `pypdf`. Omitting `--pdf` checks Markdown, source appendices and Git blobs with the Python standard library. [Working build and page counts](README.md)

```sh
python -B papers/suite/tools/verify_appendices.py --pdf
python -B neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N26.json
python -B lab/astra_boundary/check.py
python -B lab/astra_heisenberg/published_spectra.py
```

When run on the papers built from `0849561`, the negative control `python -B papers/suite/tools/verify_appendices.py --source-ref v0.4.0` reports precisely the two P2 digest mismatches and exits with status 1. Later working editions have their own source commits and comparison results. Matching an artifact digest verifies its identity. The certificate and proof checks above address separate mathematical questions.

The verifier now reads the build commit printed in the published volumes. In later editions it also checks the revision printed in the digest appendices and their Markdown sources. All declarations must resolve to one Git commit. Regenerating the working facts file can change its revision while older volumes are still on disk. The verifier continues to test those volumes against their own declared commit. An explicit `--source-ref` compares the same printed digests with the selected revision. [Appendix verifier](tools/verify_appendices.py)
