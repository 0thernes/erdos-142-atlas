# Glossary

**atlas.** The repository as a whole, and in particular the consolidated `ATLAS.md` with its registers.

**bound zoo.** `BOUND_ZOO.csv`: every known upper or lower bound on $r_k(N)$ and related quantities, with source and label.

**certificate.** A finite object (integer potential, rational dual solution, periodic word, SAT proof) that a short, separately written program checks exactly. In this series *certified* means *machine-checked certificate*; it never means human review.

**class.** The register category of a row: bug, error, issue, problem, concern, dilemma, conflict, gap, hole or blindspot (`AGENTS.md`).

**closed / handed off / open.** Register states used in P5: closed means fixed, decided with a recorded reason, accepted, refuted or not fixable; handed off means the correction is recorded and the owning lane must edit its own file; open means everything else.

**conflict.** A recorded disagreement between seats or between a seat and a source (`seats/CONFLICTS.tsv`).

**D-flow.** The sequence $D\mapsto\beta_k(D)$ of bounded-difference densities.

**dilemma.** A choice with costs either way, recorded with the decision taken.

**errata.** Recorded errors with their corrections; never deleted (E01–E34, paper errata P-1 to P-7, and edition updates U-1 to U-42).

**evidence label.** How a claim is supported: verified, derived, computer-assisted, reported, proof-checked, speculation, conjecture, unverified or paper-only (`AGENTS.md`).

**fixed-point check.** A CI test that regenerating a generated file from its inputs changes nothing.

**handoff.** A recorded request to the owner of a file to make a correction there.

**lane, seat.** One AI system (or the owner) working in its own directory. Seats do not edit each other's files.

**manifest.** A list of SHA-256 digests of files, checked in CI.

**novelty gate.** A check that every claim marked new cites a logged literature search.

**owner-only action.** An action needing the maintainer's own accounts or release controls: DOI, Zenodo, Software Heritage, ORCID works, and plain annotated release tags (unsigned by Build Standard hard rule R1 and Playbook v1.3 Finding 5).

**portal.** A related problem whose methods or results might bear on #142 (`PORTALS.csv`).

**Roth escape.** A bounded-difference optimum whose period exceeds the difference bound $D$, so that the cyclic-cap formula fails ([P1, Prop. 5.7]).

**strict-prefix method.** The exact search behind the bounded-difference upper certificates ([P1, Lemma 5.2]).

**zone.** A research direction with a status (`ZONES.csv`).
