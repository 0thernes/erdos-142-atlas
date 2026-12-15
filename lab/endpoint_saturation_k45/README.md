# Small maximal progression-free sets on intervals of every length

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)  
Working paper and verification code, version 0.2.0

**Result.** For each positive length N there is an inclusion-maximal 4-term progression-free subset of size below (3/2) N^(log(3)/log(5)), and an inclusion-maximal 5-term progression-free subset of size below (3/2) N^(log(20)/log(45)). The maximum asked for in [Erdős problem 142](https://www.erdosproblems.com/142) remains undetermined asymptotically. This manuscript makes no priority claim.

## Reproduce the result

Extract the ZIP. From this directory run the following command with Python 3.9+, Node.js and Lean 4.35.0 on the search path. No third-party Python or Node packages are required. A direct Lean executable can be supplied via `--lean`.

```sh
python -B verify.py
```

To include a fresh TeX build, install Tectonic and run `python -B verify.py --pdf`. Tectonic may fetch its TeX resources on first use. To check only the formal proof, run `lean -DwarningAsError=true Endpoint142.lean`. It uses Lean's prelude and core tactics. No Mathlib checkout is required. The proof file can be compiled in isolation.

## Reading the evidence

| File | Role |
| --- | --- |
| Endpoint142.pdf and Endpoint142.tex | Five-page paper with proofs, real-power calculation and all 47 certificates. |
| Endpoint142.lean | Formal construction, every interval length, exact powers, all certificate inequalities and dependency reports. |
| EndpointCheck.mjs and Review142.mjs | Independent tests of digit sets, interval examples, masks, and selected earlier numerical claims. |
| verify_endpoint_lift.js and verify_three_halves.js | Earlier project checks. The second already tests the radix and factor used here. |
| verify.py | Cross-checks the printed data, runs all four programs, and compiles the proof from fresh files. |
| Replay.txt | Successful run recorded before the contents were hashed. |
| Research-Audit.md | The six-source review, all 20 thematic zones and the separate 28-target roadmap. |
| Endpoint142-manifest.json | SHA-256 and intrinsic Software Heritage identifiers. The directory identifier covers only the listed files. |
| CITATION.cff | Suggested citation for this unrefereed version. |

The standalone TeX file contains its own bibliography. The separate source archive contains only that file. A regenerated PDF may have different dates or other metadata.

## Provenance and use

The Lean file adapts the [Atlas](https://github.com/0thernes/erdos-142-atlas/tree/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd) under Apache-2.0. Its header identifies the upstream modules and modifications. The JavaScript and Python verification programs are offered under MIT OR Apache-2.0. Both license texts are included. The manuscript and audit have no assigned public license here.

This is a local research package. The identifiers do not imply a third-party deposit, timestamp, endorsement, registration or peer review. The author details are supplied by the project. The paper discloses AI assistance.
