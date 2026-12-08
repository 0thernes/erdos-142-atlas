# Principles

The rules this repository follows, each with the decision it forces and the
file or check that enforces it. Every principle below is implemented
somewhere; a rule with no enforcement is not a principle, it is a wish, and
this list does not contain wishes.

The ordering matters: the owner's explicit instruction comes first, then the
hard rules in AGENTS.md, then the build standard, then convention.

## 1. Never fabricate

Every number, quote, bound and test result comes from a real source or a real
run, and anything unverified says so.

Forces: a claim without a source ID, a test ID or a theorem reference is
written as a hypothesis, not as a finding. A computed value is quoted with
the command that produced it.

Enforced by: AGENTS.md rule 1; the label vocabulary; scripts/check_numbers.py
and scripts/check_front_door.py, which recompute the numbers a front door
quotes.

## 2. Label every claim, and every finding

A claim carries one of ten labels (verified, proof-checked, paper-only,
computer-assisted, conjecture, speculation, reported, derived, unverified,
retracted) and
a finding carries exactly one of ten classes (bug, error, issue, problem,
concern, dilemma, conflict, gap, hole, blindspot).

Forces: a reader can tell how a statement was checked without reading the
argument. A label describes how the atlas checked the statement, not whether
the statement is true.

Enforced by: lab/dedupe.py holds the vocabularies; lab/tests/test_registry_schema.py
fails on any label or class outside them.

## 3. Nothing is deleted

A refuted claim keeps its row with its status; a gap keeps its row; a blindspot
stays an empty cell. Corrections are append-only.

Forces: the history of a mistake stays readable, and a later correction sits
beside the thing it corrects rather than erasing it.

Enforced by: the generator writes correction rows beside the original rows
(B006R beside B006); AGENTS.md rule 4; the OPEN_ISSUES_REGISTER keeps closed
items with their outcomes.

## 4. Derived artifacts are generated, never hand-edited

The registers, the claim ledger, the disposition ledger, the papers, the site
and the manifests all have a generator.

Forces: a hand-edited register drifts from its generator on the next run, and
the drift is invisible.

Enforced by: scripts/gen_tables.py, scripts/make_standard_docs.py,
scripts/lean_wills.py, scripts/build_white_paper.py and site/build_site.py;
the CI job regenerates and then runs git diff --exit-code over the outputs.

## 5. Every count is recomputed, never typed

A count on a front door is generated from the register it summarizes.

Forces: a typed count is wrong as soon as the register moves, and the error
is invisible to both the writer and the reader.

Enforced by: site/dossier.py refuses to print a value the register disagrees
with; scripts/check_front_door.py recomputes the findings count, the bounds
count and the three-term reach and fails when a front door disagrees.

## 6. One canonical entry point per artifact kind

There is one canonical pack, one canonical register set, one canonical site.

Forces: two live copies of the same artifact cannot both be correct, and the
reader cannot tell which to trust.

Enforced by: INDEX.md names the canonical files; the Build Standard audit
scores the repository against the build standard; the OPEN_ISSUES_REGISTER
records the decision that P1 is the canonical paper.

## 7. The open problem stays open

Nothing in this repository improves a bound on r_k(N) for large N, and no
document may suggest otherwise.

Forces: the README states what the repository contributes and what it does
not; the papers label every variant result as a variant.

Enforced by: the front-door checker rejects a label that calls an unreviewed
preprint a proof; MYTHS.md records the misreadings; LIMITATIONS.md lists what
is not claimed.

## 8. Correction is visible, not silent

A wrong number must not sit in the default view beside its correction without
a marker.

Forces: when a register row is misprinted, the row itself says so and names
its replacement.

Enforced by: the bound register rows carry the supersession in the row, the
CLAIMS.md mirror inherits it, and the front-door checker rejects the old
values.

## 9. Direct to main; CI informs and never gates

No pull requests, no required checks, no hook that blocks a commit or a push.

Forces: several lanes work in one tree, so a gate would serialise them for
nothing. A red run is a finding to fix, not a barrier.

Enforced by: AGENTS.md rule 5; every workflow in .github/workflows is
continue-on-error or informational.

## 10. Other lanes' work is cited, never rewritten

A contributing lane's own files, registers and claims stay as that lane wrote
them. The atlas cites them, cross-checks them and records a correction in its
own register under its own prefix.

Forces: the provenance of every number stays visible, and a disagreement
stays a disagreement instead of being averaged away.

Enforced by: the prose lint exempts the other lanes' trees and baselines them
with a recorded reason; the seat merge protocol in seats/MERGE_PROTOCOL.md.

## 11. Independent methods, not independent copies

A second implementation must reach the answer by a different route.

Forces: two copies of one program agree by construction and test nothing; a
transfer-matrix check and a SAT check share no code and share no failure
mode.

Enforced by: lab/sat/bruteforce.py never builds a clause and the SAT encoder
never enumerates; mcode-lab/probe re-implements the bounded-difference flow
from scratch; the cross-check recipe runs it.

## 12. A bounded search is a lower-bound device

A search over a bounded family of witnesses can never raise a certified
optimum, so it cannot decide the question it is used to decide.

Forces: the wording of every certificate claim names the direction of the
bound it establishes.

Enforced by: FINDINGS MC05 and the wording rule in ATLAS.md section 3.3.

## 13. The trusted base is stated

Every computation states what it assumes, what it proves and what label its
result carries.

Forces: a result without a stated trusted base cannot be audited, and an
unauditable result cannot be cited.

Enforced by: lab/sat/TRUSTED_BASE.md; docs/research/SCIENTIFIC_REVIEW.md;
the TRUSTED_BASE sections of the certificate archives.

## 14. Reproducibility over novelty of tooling

A new tool earns its place by making an existing claim reproducible.

Forces: the registry of tools stays small enough that a reader can learn it,
and every tool has a command that runs it.

Enforced by: the justfile is the registry of commands; the CI runs the same
commands a reader is told to run.
