# Reproducing an Atlas claim

Start with an exact Git revision. Record the revision, platform, tool versions and full
command output. A result applies to the inputs and declaration checked. The fixed-length
asymptotic in Erdős #142 remains open.

## 1. Identify the source and verify the distribution

In a clean clone, run these commands from the repository root with Python 3.12.

    git rev-parse HEAD
    git status --short
    python -B scripts/make_manifest.py --check

The manifests cover committed Git blobs, excluding the two manifest files themselves.
Check local changes separately. Matching hashes establish consistency with that revision.
They cannot establish authorship, mathematical correctness or external peer review.

## 2. Check the Lean inventory and selected evidence

    python -B scripts/lean_index.py
    git diff --exit-code -- docs/LEAN_INDEX.md docs/LEAN_FENCE.tsv
    python -B scripts/lean_sorry_fence_audit.py
    python -B scripts/check_sorry_allowlist.py

Read the [source inventory](docs/LEAN_INDEX.md) alongside the
[trust disclosure](formalization.yaml). An admitted specification, a negative test
and a completed proof play different roles. Static checks can identify certain tokens
and count declarations. They do not elaborate terms or check imported axioms.

For the [unconditional strict quarter bound](lab/strict_quarter/README.md), use
Lean 4.35.0. Set LEAN_EXE to the matching executable if needed.

    python -B lab/strict_quarter/replay.py

Compare the output with the [recorded run](lab/strict_quarter/replay.txt).
The target is Strict.strict_quarter. The independent statement of its conclusion,
all_finite_competitors, compares the same infinite set with every finite competitor.
Check the quantifier order and the positive integer q in the [source](lab/strict_quarter/Audit.lean).
Both reports should list only propext, Classical.choice and Quot.sound.
A replay failure needs investigation even if a prior receipt passed.

For the bounded-difference six-term cutoff at D=11 the density is 58/89.
The [cutoff study](lab/dflow17/README.md) separates the Lean reduction from the
finite C++ certificate checks. Replaying the former alone leaves the computation unchecked.
The D=12 bound has a separate [proof and scope](lab/dflow17/k6d12/README.md).

## 3. Regenerate the registers and lab outputs

    python -B scripts/gen_tables.py
    python -B lab/analysis.py
    python -B scripts/make_standard_docs.py --claims-and-data
    git diff --exit-code -- FINDINGS.tsv BOUND_ZOO.csv ZONES.csv PORTALS.csv CLAIMS.md lab/out data/MANIFEST.sha256
    python -B -m unittest discover -s lab/tests -v

The lab reads cached records for the bounded-difference problem. A matching table
can reproduce the published summary without rerunning every solver.
The [continuous integration workflow](.github/workflows/ci.yml) specifies additional
dependencies and separate commands for SAT, C++, certificate and publication tests.

## 4. Check the finite computations

From the repository root run the following commands in order.

    cd erdos142-codex-computation
    python -B finite_range.py verify
    python -B constraint_cores.py verify
    cd ..
    python -B verify_halves.py

For the separate MCode implementation install its numerical dependencies in a fresh
environment. Record the solver version and investigate any conflicting witness or bound.

    python -m pip install -r mcode-lab/probe/requirements.txt
    python -B mcode-lab/probe/mcode_verify.py --all

## 5. Check the published papers

Use a full Git history and the pinned publication dependencies in a Python 3.12
environment. Installation may require a network connection.

    python -m pip install --require-hashes -r requirements.lock
    python -B -m unittest discover -s scripts -p test_academic_pack.py
    python -B scripts/verify_academic_pack.py . --require-zip --strict-current
    python -B papers/suite/tools/verify_appendices.py --pdf
    python -B papers/suite/tools/verify_glyphs.py

The publication tests compare input files, displayed material and selected proof metadata.
They do not prove that every mathematical sentence matches a Lean declaration.
For example, to rebuild the strict quarter manuscript, run the command below in
[its directory](lab/strict_quarter/), using Tectonic with the needed TeX packages available.

    tectonic StrictQuarter.tex

Compare the mathematical text, hypotheses and citations with the committed PDF.
Typesetting metadata can differ across environments. Preserve the committed files
and record any differences separately.

## Independent replication log

| Date | Who | What was replicated | Result | Notes |
|---|---|---|---|---|
| 2026-11-30 | MCode seat (independent solver, three routes) | 24 certificates, 13 + 19 frontier lists, 256 families, 69 r_k values, 48 brute-force comparisons | PASS, 0 conflicts | a different implementation, not a re-run |
| 2026-11-30 | Grok seat (DRAT/LRAT via drat-trim) | exact r_k for k = 3,4,5,6 up to N = 77, 67, 102, 80 | PASS | certificates external (arXiv 2606.04016) |
| 2026-11-30 | Neon4 seat (Rust solver + Rust verifier + C++ replay) | beta_3(D) = 8/27 for 19 ≤ D ≤ 26 | PASS | 14,273,328 vertices, 19,925,242 edges |

Open: an external replication by someone who did not build any of this. Until then the
atlas is internally cross-checked, not independently replicated.
