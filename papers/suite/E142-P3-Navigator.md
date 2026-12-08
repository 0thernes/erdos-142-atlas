# A Navigator to the Erdős #142 Atlas: Contents, Index, Glossary, Notation and Summary

*Erdős #142 Atlas paper series, P3 (atlas release v0.24.0)*

Alexander S. Donahue (0thernes), maintainer  
Independent researcher (no institution); ORCID 0009-0006-8168-9648  
Drafted by the Grok seat (an AI system) of the multi-seat Erdős #142 atlas  
Not peer-reviewed  
License: Apache-2.0 (repository); OEIS data CC BY-SA 4.0

7 December 2026 (US Pacific, UTC−8)

## Abstract

**In brief.** The entry point to the series: a one-page summary, a reading guide, generated contents of all five papers, a map of the repository, a glossary, the single notation table and an index. It contains no new mathematics.

This is the companion and entry point of the five-paper series on Erdős Problem #142 and the multi-seat atlas that studies it (`0thernes/erdos-142-atlas`, release v0.24.0, build commit `1cff550431a9232aa400c4fa75fb1f9cbbd16e93`). It contains no new mathematics. It gives an executive summary of the whole series; a reading guide; the contents of all five papers, generated from their sources; a map of the repository (3,844 tracked files); a glossary and a table of notation; a subject index generated from the paper sources; and the series' conclusions. Erdős #142 is open. The atlas does not solve it and does not claim to; its contribution is a careful consolidation of bounds, exact finite computations, machine-checked certificates and a complete error register, produced with heavy AI assistance and not reviewed by a human mathematician.

**Keywords:** Erdős problems; arithmetic progressions; research atlas; glossary; index.

**MSC 2020:** 11B25 (primary); 00A20, 68V15 (secondary).

# 1 Executive summary

**The problem.** Erdős Problem \#142 asks for an asymptotic formula for
$`r_k(N)`$, the largest size of a subset of $`\{1,\dots,N\}`$ with no
$`k`$-term arithmetic progression. It is open for every $`k\ge3`$. For
$`k=3`$ Behrend-type constructions give
$`r_3(N)\ge N\exp(-(C+o(1))\sqrt{\log N})`$; in natural logarithms the
reported constant fell from $`2\sqrt{\log(24/7)}\approx2.220039`$
(Elsholtz, Hunter, Proske and Sauermann) to
$`2\sqrt{\log(250/73)}\approx2.219010`$ (555tery, Lean-checked) and, in
a preprint of 30 November 2026, to below $`2.17035`$ (Elsholtz and Roth)
(Elsholtz and Roth 2026); see \[P1, §2\]. Raghavan’s preprint (Theorem
1.4) gives $`r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})`$ for some
$`c>0`$ (Raghavan 2026). Earlier upper bounds have exponents $`1/9`$
(Bloom and Sisask 2023) and $`1/12`$ (Kelley and Meka 2023). Whether the
normalized defect exponent converges remains open \[P1, §2\].

**What the atlas is.** A public repository in which several AI “seats”
(Grok, Astra, Codex/OpenCode, Neon, MCode, Opus, Google-AI search and
others) and one human maintainer recorded what they found about \#142.
At this release it holds 777 findings rows, a bound zoo of 290 entries,
80 research zones, 88 portals to related problems, 53 distinct conflicts
between seats, and 794 commits.

**What the atlas establishes.** The exact bounded-difference densities
reach **$`D=84`$** for three terms ($`\beta_3(52\text{--}64)=14/65`$,
$`\beta_3(65\text{--}68)=14/69`$, $`\beta_3(69\text{--}84)=1/5`$),
**$`D=34`$** for four terms ($`\beta_4(22)=16/39`$,
$`\beta_4(23\text{--}26)=11/27`$, $`\beta_4(27\text{--}34)=2/5`$, sharp
intercept 32), **$`D=24`$** for five terms
($`\beta_5(7\text{--}24)=16/25`$, tightened to
$`5/9\le\beta_5(25\text{--}26)\le 3/5`$, sharp intercept 38), and
**$`D=10`$** for six terms ($`\beta_6(5\text{--}10)`$ exact, minimal
period $`\ge412`$ at $`D=8`$, constructive all-period cyclic ceiling
$`\sup_{P\ge8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3`$, and
$`13/20\le\beta_6(11)\le 15/23`$) — **118 additional exact entries**
beyond Raff–Zeilberger 2009. In finite groups, `Order64AbelianComplete`
closes **all 11/11 order-64 abelian optima directly in Lean** (345/345
pure-RUP LRAT proofs in `lab/order64_lrat/` + independent
`Order64_Z8xZ8_LRAT`), `Order64CommutatorStaircase` closes the 5-group
**Order-64 Commutator Rigidity Staircase (`36,36,36,34,32`)**
($`H_4=32`$, $`\mathrm{Twist}_2=34`$, plus
$`\alpha_4(Q_8\times Q_8)=28<32`$) in Lean, `HeisenbergH5`/`H5AffineCap`
close $`\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42`$ self-contained,
`Z4RankObstruction` proves
$`\alpha_4((\mathbb{Z}/4\mathbb{Z})^n)\le 2^{n-1}(2^n+1)`$ sharp if and
only if $`n\in\{1,2,3\}`$, and `Extraspecial3APEscape`,
`NonAbelianOrder16Atlas`, `NonAbelianInfiniteAP4` ($`D_{2n}/Q_{4n}`$),
and `NonAbelianOrder32Splitting` map all 51 order-32 groups
($`Q_{32}=8<9\le\alpha_3(A)`$). The relaxation results include
$`\mathrm{SA}_1(N)=4N/7`$, PSD onset at $`N=15`$, dual unconditional
Lean Theorem 5.13, **two independent Lean proofs of exact zero-gap
$`\lim U_{\mathrm{full}}(N)/N = 6/13`$** (`SA2ExactLimit`, 5-kernel
`SA2ExactSixThirteenths`), **Rook-Placement SA** (`RookFolnerSA`: exact
$`\mathrm{SA}_2(H_4)\to 21/34`$, $`\mathrm{SA}_2(H_5)\to 52/73`$, strict
$`\mathrm{SA}_3(H_3)\in[8/21, 8/19]<6/13`$), exact all-$`k`$
$`\mathrm{SA}_1`$ (`SAHierarchyExact`), all-round
$`\mathrm{SA}_t(H_3(N))\ge\frac{2(t+1)}{t^2+3t+3}N`$, **strict
$`L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})`$**
(`Lasserre3CyclicSOS`, Rust to $`p=23,29`$), and standalone 18-module
5-kernel `lab/neon_spectral_sos/` proving unconditional
$`L_2(H_3(N))\ge N^{2/3}/2`$ ($`\forall N\ge1000`$), cyclic $`p=41`$
prime gap, interval $`L_2<0.400`$, and 0-axiom 3-AP Avoider–Enforcer
parity paradox. In saturation, `SaturationK4Exact` proves
$`N\le \lvert S\rvert^2`$ ($`k\ge4`$) versus
$`2N\le 3\lvert S\rvert^2-\lvert S\rvert`$ ($`k=3`$) with exact
$`s_4(1\text{--}46)`$ + 30/30 LRAT, `PrimeBaseSaturation` proves the
uniform $`k`$-independent constant-16 $`k\ge 4`$ energy barrier
(sharpening `SaturationEnergyGap`’s $`k^2`$), $`s_k((k+1)^t)\le(k-1)^t`$
whenever $`k+1`$ is prime, and sub-$`N^{4/5}`$ $`s_5(43^t)\le 20^t`$.
For positional games, Lean closes all-$`N`$ Maker–Breaker thresholds for
$`k=3`$ ($`5/10`$), $`k=4`$ ($`13/17`$, dual proofs), and $`k=5`$
Maker-first $`N\ge28`$ (exact $`M_{\mathrm{MF}}(5)=28`$,
$`31\le M_{\mathrm{BF}}(5)\le37`$) plus complete all-$`N`$
Avoider–Enforcer parity oscillations (`AvoiderEnforcerOscillation`); for
log-concavity, $`87\le N\le 100`$ is triple-verified (`OI24` closed)
with a new failure at $`N=104`$ ($`\rho=0.9374`$). Default-CI Lean
(`126` targets, 13,293 proved-tier theorems across 608 proved files, 0
sorry) proves $`r_3(N)`$ ($`0\le N\le 49`$), $`r_4(N)`$
($`0\le N\le 30`$), $`r_5(N)`$ ($`0\le N\le 28`$), $`r_6(N)`$
($`0\le N\le 29`$), and unconditional Prop. 5.7 + $`\beta_3(D)`$
($`1\le D\le 18`$). The unrestricted asymptotic formula remains open.
See \[P1, §§5–8\].

**How it is checked.** By machine: exact-arithmetic certificates with
separately written verifiers, SAT proofs checked by `drat-trim` and by
the formally verified checker `cake_lpr`, Lean 4 kernel checks,
fixed-point CI and SHA-256 manifests (\[P2\]). “Certified” in this
series means a machine-checked certificate, never human review. No human
mathematician has refereed any argument.

**What is wrong or open.** Every known error is kept with its status
(\[P5, §3\]); every conflict between seats has a decision or a handoff
(\[P5, §4\]); the open mathematical questions are ranked in \[P5, §1\];
the owner-only actions (DOI, external archival identifiers, plain
release tags per Build Standard R1) are in \[P5, §6\].

# 2 How to read the series

| paper | title | read it for | length |
|----|----|----|----|
| P1 | Main White Paper (edition 8.0) | the problem, the frontier, every result with its evidence label, novelty, errata, open questions | 54 pp. |
| P2 | Methods, Verification and Audit Dossier | how each claim was produced, tested, certified and can be falsified or reproduced | 24 pp. |
| P3 | Navigator (this paper) | contents, repository map, glossary, notation, index, summary | 9 pp. |
| P4 | Atlas: Maps, Taxonomy and Entity Model | the structure of the atlas: classes, entities, dependency graphs, charts from the registers | 17 pp. |
| P5 | Open Problems, Errata and Risk Register | what is open, wrong, uncertain or risky, as a research agenda | 14 pp. |

The five papers. Each can be read alone; cross-references have the form
\[P2, §3\].

A mathematician should read P1 §§1–2, §5 and §11, then P5 §1. An auditor
should read P2, then P5 §§2–4. A newcomer to the repository should read
this paper’s §4, then P4. Historical editions of the main paper are
preserved in `grok-dossier/WHITE_PAPER_edition2.1.md` (edition 2.1),
while `white-paper/` holds the current 10-format consolidated academic
white-paper edition rebuilt at each release (`v0.24.0`).

# 3 Contents of the series

| paper | § | title |
|----|----|----|
| P1 | 1 | Introduction |
| P1 | 1.1 |    The problem |
| P1 | 1.2 |    History, as recorded in the atlas |
| P1 | 1.3 |    What this paper is |
| P1 | 1.4 |    Conventions |
| P1 | 2 | State of the art |
| P1 | 2.1 |    Upper and lower bounds |
| P1 | 2.2 |    What is not known |
| P1 | 2.3 |    Exact finite data in the literature |
| P1 | 3 | Definitions and notation |
| P1 | 4 | Verification architecture |
| P1 | 5 | Theorems, lemmas and propositions |
| P1 | 5.1 |    Basic lemmas on bounded differences |
| P1 | 5.2 |    The bridge between the D-flow and $`r_3`$ |
| P1 | 5.3 |    The ratio question |
| P1 | 5.4 |    Relaxation hierarchies on $`H_3(N)`$ |
| P1 | 5.5 |    Constructions |
| P1 | 5.6 |    Saturation (the opposite problem) |
| P1 | 5.7 |    Formal statements |
| P1 | 5.8 |    Groups and games |
| P1 | 6 | Computational records |
| P1 | 6.1 |    Bounded-difference densities |
| P1 | 6.2 |    Exact values of $`r_k`$ and counts |
| P1 | 6.3 |    Relaxation hierarchy on $`H_3(N)`$ |
| P1 | 6.4 |    Saturation, log-concavity, groups and games |
| P1 | 7 | Novelty assessment |
| P1 | 8 | Errata |
| P1 | 8.1 |    Errors about the literature (made in AI-generated sources and corrected in the atlas) |
| P1 | 8.2 |    Consolidated atlas errata E01–E15 (status re-checked for this edition) |
| P1 | 8.3 |    New errata found while preparing this edition |
| P1 | 8.4 |    Errata to edition 2.0 of this paper |
| P1 | 8.5 |    Errata to edition 2.1 of this paper |
| P1 | 8.6 |    Updates in the audited printing of edition 3.2 (1 December 2026) |
| P1 | 8.7 |    Updates in edition 3.3 (2 December 2026, atlas v0.9.0) |
| P1 | 8.8 |    Updates in editions 3.4–3.5 (2 December 2026, atlas v0.10.0–v0.12.0) |
| P1 | 8.9 |    Updates in edition 4.0 (2 December 2026, atlas v0.14.0) |
| P1 | 8.10 |    Updates in editions 4.1–5.0 (2 December 2026, atlas v0.15.0–v0.16.0) |
| P1 | 8.11 |    Updates in edition 5.1 (2 December 2026, atlas v0.17.0) |
| P1 | 8.12 |    Updates in edition 5.2 (2 December 2026, atlas v0.17.1) |
| P1 | 8.13 |    Updates in edition 5.3 (2 December 2026, atlas v0.17.2) |
| P1 | 8.14 |    Updates in edition 6.0 (2 December 2026, atlas v0.18.0) |
| P1 | 8.15 |    Updates in edition 7.0 (2 December 2026, atlas v0.19.0) |
| P1 | 8.16 |    Updates in edition 7.1 (2 December 2026, atlas v0.19.1) |
| P1 | 8.17 |    Updates in edition 7.2 (2 December 2026, atlas v0.19.2) |
| P1 | 8.18 |    Updates in edition 7.3 (3 December 2026, atlas v0.19.3) |
| P1 | 8.19 |    Updates in edition 7.4 (3 December 2026, atlas v0.19.4) |
| P1 | 8.20 |    Updates in edition 7.5 (3 December 2026, atlas v0.19.5) |
| P1 | 8.21 |    Updates in edition 7.6 (3 December 2026, atlas v0.19.6) |
| P1 | 8.22 |    Updates in edition 7.7 (3 December 2026, atlas v0.19.7) |
| P1 | 8.23 |    Updates in edition 7.9 (3 December 2026, atlas v0.19.9) |
| P1 | 8.24 |    Updates in edition 7.10 (3 December 2026, atlas v0.19.10) |
| P1 | 8.25 |    Updates in edition 7.11 (3 December 2026, atlas v0.19.11) |
| P1 | 8.26 |    Updates in edition 8.0 (3 December 2026, atlas v0.20.0) |
| P1 | 8.27 |    Updates in editions 8.1–12.0 (6–7 December 2026, atlas v0.21.0–v0.24.0) |
| P1 | 9 | Reproducibility |
| P1 | 10 | Cross-seat attribution |
| P1 | 11 | Open questions, problems, risks and gaps |
| P1 | 11.1 |    Open mathematical questions |
| P1 | 11.2 |    Problems with the methods |
| P1 | 11.3 |    Errors, bugs and holes (open at this edition) |
| P1 | 11.4 |    Risks |
| P1 | 11.5 |    Dilemmas and conflicts |
| P1 | 11.6 |    Blind spots and gaps |
| P1 | 11.7 |    Contemplations |
| P1 | 12 | Limitations and threats to validity |
| P1 | 13 | Statements |
| P2 | 1 | Scope and vocabulary |
| P2 | 1.1 |    What this paper covers |
| P2 | 1.2 |    Evidential words, defined |
| P2 | 1.3 |    Status of this paper |
| P2 | 2 | The research process |
| P2 | 2.1 |    Seats and lanes |
| P2 | 2.2 |    Registers |
| P2 | 2.3 |    Merge and deduplication |
| P2 | 2.4 |    Pre-registration |
| P2 | 2.5 |    Novelty search |
| P2 | 3 | Tests and continuous integration |
| P2 | 3.1 |    The ladder |
| P2 | 3.2 |    What the tests do not cover |
| P2 | 4 | Certificates and how to check them |
| P2 | 4.1 |    Formats |
| P2 | 4.2 |    Commands |
| P2 | 4.3 |    Lean coverage |
| P2 | 4.4 |    How to check without trusting any seat |
| P2 | 5 | Auditing and cross-model review |
| P2 | 5.1 |    Independent implementations |
| P2 | 5.2 |    Cross-model review |
| P2 | 5.3 |    What review by AI seats is worth |
| P2 | 5.4 |    Audits of the repository itself |
| P2 | 6 | Falsifiability |
| P2 | 7 | Reproducibility, checksums and authentication |
| P2 | 7.1 |    Reproducing |
| P2 | 7.2 |    Checksums |
| P2 | 7.3 |    Authentication and provenance |
| P2 | 8 | Threats to validity |
| P2 | 9 | Disclosure of AI use |
| P2 | 10 | Conclusion |
| P3 | 1 | Executive summary |
| P3 | 2 | How to read the series |
| P3 | 3 | Contents of the series |
| P3 | 4 | Map of the repository |
| P3 | 5 | Glossary |
| P3 | 6 | Notation |
| P3 | 7 | Subject index |
| P3 | 8 | Conclusions of the series |
| P4 | 1 | Taxonomy |
| P4 | 1.1 |    The repository |
| P4 | 1.2 |    The research space |
| P4 | 1.3 |    The finding classes |
| P4 | 2 | Entity–relationship model |
| P4 | 3 | Dependency and relationship graphs |
| P4 | 3.1 |    Theorems of the main white paper |
| P4 | 3.2 |    Claims and the evidence that checks them |
| P4 | 3.3 |    Cross-references in the findings register |
| P4 | 3.4 |    Coverage |
| P4 | 4 | Charts of the mathematical data |
| P4 | 5 | Conflicts and the register |
| P4 | 6 | Limitations of this map |
| P5 | 1 | Mathematical agenda |
| P5 | 1.1 |    The open questions |
| P5 | 1.2 |    Problems with the methods |
| P5 | 1.3 |    Blind spots of the literature search |
| P5 | 2 | The register at this release |
| P5 | 2.1 |    Summary |
| P5 | 2.2 |    Sweep items |
| P5 | 3 | Errata |
| P5 | 4 | Conflicts, dilemmas and the decisions taken |
| P5 | 5 | Risks |
| P5 | 6 | What only the owner can do |
| P5 | 7 | Conclusion |

Every numbered section of the five papers, generated from their sources
by `tools/navigator.py`.

# 4 Map of the repository

The repository has 3,844 tracked files at build commit
`1cff550431a9232aa400c4fa75fb1f9cbbd16e93`. Table 3 counts them by
top-level directory; Table 4 names the files a reader is most likely to
need. P4 describes how they relate.

| directory                    | files |
|------------------------------|-------|
| `lab`                        | 1207  |
| `lean`                       | 615   |
| `research_notes`             | 343   |
| `papers`                     | 331   |
| `erdos142-opus-computation`  | 304   |
| `grok-dossier`               | 304   |
| `neon4-dossier`              | 250   |
| `docs`                       | 86    |
| `(root files)`               | 78    |
| `scripts`                    | 66    |
| `seats`                      | 50    |
| `mcode-lab`                  | 48    |
| `opus-dossier`               | 35    |
| `tsotchke`                   | 33    |
| `site`                       | 21    |
| `white-paper`                | 19    |
| `.github`                    | 12    |
| `repo-checklist`             | 11    |
| `palomar-package`            | 10    |
| `google-ai-search`           | 9     |
| `erdos142-codex-computation` | 6     |
| `.cursor`                    | 1     |
| `LICENSES`                   | 1     |
| `data`                       | 1     |
| `evals`                      | 1     |
| `examples`                   | 1     |
| `reports`                    | 1     |

Tracked files by top-level directory. Source: `git ls-files` at the
build commit.

| path | what it is | owner |
|----|----|----|
| `README.md`, `INDEX.md` | entry points; index of every lane | atlas |
| `ATLAS.md`, `FINDINGS.tsv` | the consolidated atlas and the findings register | atlas owners |
| `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv` | bounds, research zones, related problems | atlas owners |
| `AGENTS.md` | rules for every seat: classes, labels, no editing another seat’s files | owner |
| `seats/CONFLICTS.tsv`, `seats/MERGE_LOG.md` | conflicts between seats; the merge log | shared |
| `grok-dossier/OPEN_ISSUES_REGISTER.md` | generated register of open items (sweep, errata, conflicts, findings, owner-only) | Grok |
| `grok-dossier/resolutions.tsv` | decisions taken at v0.4.0, with reasons | Grok |
| `papers/suite/` | this paper series: sources, generators, figures, PDFs | Grok |
| `docs/` | standard documents: verification, errata, data dictionary, privacy | shared |
| `lab/`, `lab/out/coverage.csv` | the shared lab and its claim de-duplication output | shared |
| `neon4-dossier/lean`, `lean/` | Lean 4 projects | Neon, atlas |
| `CHANGELOG.md`, `VERSION`, `CITATION.cff` | release history, version, citation | owner |
| `LICENSE`, `NOTICE`, `REUSE.toml` | Apache-2.0; third-party licenses | owner |

Key files. All paths are relative to the repository root.

# 5 Glossary

**atlas.** The repository as a whole, and in particular the consolidated
`ATLAS.md` with its registers.

**bound zoo.** `BOUND_ZOO.csv`: every known upper or lower bound on
$`r_k(N)`$ and related quantities, with source and label.

**certificate.** A finite object (integer potential, rational dual
solution, periodic word, SAT proof) that a short, separately written
program checks exactly. In this series *certified* means
*machine-checked certificate*; it never means human review.

**class.** The register category of a row: bug, error, issue, problem,
concern, dilemma, conflict, gap, hole or blindspot (`AGENTS.md`).

**closed / handed off / open.** Register states used in P5: closed means
fixed, decided with a recorded reason, accepted, refuted or not fixable;
handed off means the correction is recorded and the owning lane must
edit its own file; open means everything else.

**conflict.** A recorded disagreement between seats or between a seat
and a source (`seats/CONFLICTS.tsv`).

**D-flow.** The sequence $`D\mapsto\beta_k(D)`$ of bounded-difference
densities.

**dilemma.** A choice with costs either way, recorded with the decision
taken.

**errata.** Recorded errors with their corrections; never deleted
(E01–E34, paper errata P-1 to P-7, and edition updates U-1 to U-42).

**evidence label.** How a claim is supported: verified, derived,
computer-assisted, reported, proof-checked, speculation, conjecture,
unverified or paper-only (`AGENTS.md`).

**fixed-point check.** A CI test that regenerating a generated file from
its inputs changes nothing.

**handoff.** A recorded request to the owner of a file to make a
correction there.

**lane, seat.** One AI system (or the owner) working in its own
directory. Seats do not edit each other’s files.

**manifest.** A list of SHA-256 digests of files, checked in CI.

**novelty gate.** A check that every claim marked new cites a logged
literature search.

**owner-only action.** An action needing the maintainer’s own accounts
or release controls: DOI, Zenodo, Software Heritage, ORCID works, and
plain annotated release tags (unsigned by Build Standard hard rule R1
and Playbook v1.3 Finding 5).

**portal.** A related problem whose methods or results might bear on
\#142 (`PORTALS.csv`).

**Roth escape.** A bounded-difference optimum whose period exceeds the
difference bound $`D`$, so that the cyclic-cap formula fails (\[P1,
Prop. 5.7\]).

**strict-prefix method.** The exact search behind the bounded-difference
upper certificates (\[P1, Lemma 5.2\]).

**zone.** A research direction with a status (`ZONES.csv`).

# 6 Notation

| symbol | meaning |
|----|----|
| $`[N]`$ | $`\{1,\dots,N\}`$ |
| $`k`$-AP | a set $`\{a,a+d,\dots,a+(k-1)d\}`$ of $`k`$ integers with common difference $`d\ge 1`$ |
| $`r_k(N)`$ | largest size of a $`k`$-AP-free subset of $`[N]`$ (Erdős \#142 asks for its asymptotics) |
| $`\alpha_k(N)`$ | the density $`r_k(N)/N`$ |
| $`f_{k,D}(n)`$, $`f_D(n)`$ | largest number of ones in a 0/1 word of length $`n`$ with no $`k`$ ones in progression with difference $`1\le d\le D`$; $`f_D=f_{3,D}`$ |
| $`\beta_k(D)`$ | bounded-difference density $`\lim_{n\to\infty}f_{k,D}(n)/n=\inf_n f_{k,D}(n)/n`$ (P1 Lemma 5.1); the map $`D\mapsto\beta_k(D)`$ is the *D-flow* |
| $`\sigma(w)`$, $`p/q`$, $`M`$ | certificate score $`q\cdot\#\text{ones}(w)-p\,\lvert w\rvert`$, target density, maximal score: $`q\,f_{k,D}(n)\le pn+M`$ |
| $`\operatorname{cap}_k(\mathbb{Z}_P)`$ | largest size of a subset of $`\mathbb{Z}/P\mathbb{Z}`$ with no nontrivial $`k`$-AP ($`k=3`$ is A304884; for $`k=6`$, $`\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3`$) |
| $`\alpha_k(G)`$, $`\alpha_k^{\mathrm{anti}}(\mathbb{Z}_n)`$ | largest size of a subset of a finite group $`G`$ avoiding nontrivial right-power progressions $`a,ad,\dots,ad^{k-1}`$ (complete 11/11 order-64 abelian atlas, 5-group Order-64 Commutator Rigidity Staircase $`36>34>32`$, $`Q_8\times Q_8=28`$, $`H_m`$, dihedral $`D_{2n}`$, dicyclic $`Q_{4n}`$, extraspecial $`E_d^\pm`$, and 51-group order-32 non-abelian atlas); $`\alpha_k^{\mathrm{anti}}(\mathbb{Z}_n)`$ is the maximum subset avoiding anti-progressions (used in $`\alpha_4(Q_{4n})=\alpha_4(\mathbb{Z}_{2n})+\alpha_4^{\mathrm{anti}}(\mathbb{Z}_{2n})`$) |
| $`m_3(\mathrm{AG}(3,q))`$ | maximum size of a 4-point-collinearity-free cap in the 3-dimensional affine space over $`\mathbb{F}_q`$ ($`\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42`$) |
| $`I_3(N)`$, $`T(N,j)`$, $`\rho(N)`$ | number of 3-AP-free subsets of $`[N]`$; number with $`j`$ elements (A051013, A334187); top-coefficient log-concavity ratio $`\rho(N)=T(N,r_3-1)^2/(T(N,r_3-2)\,T(N,r_3))`$ ($`\rho<1`$ fails; for example, $`\rho(104)=0.937430`$) |
| $`Z_N(z)`$ | independence polynomial $`\sum_j T(N,j)z^j`$ of $`H_3(N)`$ |
| $`H_k(N)`$ | $`k`$-uniform hypergraph on $`[N]`$ whose edges are the nonconstant $`k`$-APs ($`H_3(N)`$ for triples) |
| $`\mathrm{SA}_t(H_k(N))`$, $`B(m,n)`$, $`R(k,r)`$ | round-$`t`$ Sherali–Adams linear relaxation of $`H_k(N)`$ (for $`t=1`$, exact limit $`(k-1)^2/(k^2-k+1)`$) and Rook-Placement polynomials on $`m\times n`$ Følner grids giving exact $`\mathrm{SA}_2(H_4)/N\to 21/34`$, $`\mathrm{SA}_2(H_5)/N\to 52/73`$, and strict $`\mathrm{SA}_3(H_3)/N\le 8/19 < 6/13`$ |
| $`\mathrm{SA}_1^{+}(N)`$ | first PSD lift ($`\mathrm{SA}_1`$ plus a PSD moment matrix); written $`G(N)`$ before v0.5.0, renamed because `docs/NOTATION.md` uses $`G_k(N)`$ for the defect |
| $`G_k(N)`$ | defect $`\log(N/r_k(N))`$ |
| $`e_3(N)`$ | normalized defect exponent $`\log G_3(N)/\log\log N`$; Raghavan’s preprint and the construction lower bound give $`1/6\le\liminf e_3\le\limsup e_3\le 1/2`$ |
| $`U_{\mathrm{full}}(N)`$, $`U(N)`$ | full pure linear second-round Sherali–Adams value on $`H_3(N)`$ (also written $`\mathrm{SA}_{R2}(N)`$); exact zero-gap limit $`\lim_{N\to\infty}U_{\mathrm{full}}(N)/N = 6/13`$ (Q6 closed) |
| $`L_2(n)`$, $`L_t^+(G)`$ | order-2 (degree-4 Boolean SoS) and order-$`t`$ PSD Lasserre relaxation values; $`L_2(H_3(N))\ge N^{2/3}/2`$ ($`N\ge 1000`$) and strict $`L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})`$ |
| $`s_k(N)`$, $`E_{1,1}(A)`$, $`E_{2,1}(A)`$ | least size of an inclusion-maximal $`k`$-AP-free subset of $`[N]`$ and asymmetric additive energies bounding $`(N-\lvert A\rvert)^2\le 16\lvert A\rvert\max(E_{1,1}(A), E_{2,1}(A))`$ for $`k\ge 4`$ ($`s_3(N)=\Theta(\sqrt{N})`$, $`s_k(N)/\sqrt{N}\to\infty`$ for $`k\ge 4`$, exact $`s_4(1\text{--}46)`$ + 30/30 LRAT, prime-base $`s_5(43^t)\le 20^t < N^{4/5}`$) |
| $`M_{\mathrm{MF}}(k)`$, $`M_{\mathrm{BF}}(k)`$ | Maker-first and Breaker-first $`k`$-AP Maker–Breaker thresholds on $`[N]`$ ($`k=3`$: $`5/10`$; $`k=4`$: $`13/17`$; $`k=5`$: $`M_{\mathrm{MF}}(5)=28`$, $`31\le M_{\mathrm{BF}}(5)\le 37`$); paired with strict Avoider–Enforcer parity monotonicity and quadruple $`k=4`$ oscillation (10–15 AF / 11–16 EF) |
| $`H_m`$, $`D_{2n}`$, $`Q_{4n}`$, $`E_d^\pm`$ | Heisenberg group over $`\mathbb{Z}/m\mathbb{Z}`$ (order $`m^3`$, subscript only; not $`H_k(N)`$), dihedral group, generalized quaternion/dicyclic group, and extraspecial 2-group |
| $`\log`$ | natural logarithm; $`\log_2`$ when base 2 is meant |
| $`f\sim g`$, $`f=o(g)`$, $`f=O(g)`$, $`f\asymp g`$ | $`f/g\to 1`$; $`f/g\to 0`$; $`\lvert f\rvert\le Cg`$ eventually; $`f=O(g)`$ and $`g=O(f)`$ |
| $`x\approx 0.4194`$ | decimal shown to the printed digits; upper bounds are rounded up and lower bounds down |
| E$`nn`$, OI$`nn`$, CP$`nn`$, AX$`nn`$, GR$`nnn`$, NW$`*`$, O64$`*`$, FP$`*`$, AG19$`*`$ | erratum, sweep item, conflict, owner-only action (in `grok-dossier/alex_only.tsv`; `FINDINGS.tsv` reuses the AX prefix for research rows, see MC33), Grok, Neon-wave, Order-64 Staircase, Four-Pillar, and Antigravity register rows |

Notation for the whole series. This table is the canonical symbol list
of the atlas; the prose and glyph conventions (when to write ≤ or `\le`,
claim wording, rounding, register ids) are in `docs/NOTATION.md`.
Definitions are in \[P1, §3\].

# 7 Subject index

The index lists, for each term, the numbered sections of P1, P2, P4 and
P5 whose text matches it. It is generated from the sources, so it is
complete for the listed terms but blind to synonyms not in the pattern
(`tools/navigator.py`).

| term | P1 | P2 | P4 | P5 |
|----|----|----|----|----|
| arithmetic progression (AP) | 1.1, 2.3, 3, 5.2, 5.4, 5.5, 5.6, 5.8, 6.1, 6.4, 7, 8.1 … | 4.1, 6 | 4 | 1.1, 1.3 |
| $`r_k(N)`$ | 1.1, 1.2, 2.1, 2.2, 3, 4, 5.2, 5.3, 5.4, 5.5, 5.7, 6.2 … | 4.1, 4.2, 8 | · | 1.1, 1.3 |
| bounded-difference density $`\beta_k(D)`$ | 2.3, 3, 5.1, 5.2, 6.1, 6.2, 7, 10, 11.1, 11.6, 12 | 2.4, 4.1, 4.4, 5.1, 6, 8 | 3.1, 4 | 1.1, 1.3 |
| Behrend construction | 1.2, 2.1, 5.2, 5.5, 7, 8.1, 8.6, 8.8, 8.20, 8.27, 11.1, 11.6 … | 4.2, 5.2, 6, 8 | · | · |
| Kelley–Meka bound | 5.2, 5.3, 7, 8.3, 8.7, 8.26, 11.7 | 8 | 3.1 | · |
| Bloom–Sisask bound | 1.2, 2.1, 5.2, 5.3, 5.7, 7, 8.2, 8.3, 8.7, 8.8, 10, 11.4 … | 8 | · | 5 |
| Raghavan preprint | 2.1, 5.2, 5.3, 8.1, 8.7, 8.18, 8.22, 11.1, 11.4, 11.5, 11.7 | 5.2, 6, 8 | 3.1 | 5 |
| Sherali–Adams (SA) | 3, 4, 5.4, 6.3, 7, 8.3, 8.5, 8.8, 8.9, 8.10, 8.11, 8.12 … | 3.1, 4.1, 4.2, 4.4, 5.1, 6, 7.3 | 3.2 | 1.1, 1.3, 4, 7 |
| Lasserre / PSD lift | 3, 5.4, 6.3, 6.4, 7, 8.8, 8.9, 8.14, 8.27, 10, 11.1, 11.2 … | 4.1, 4.2, 6 | 3.2 | 1.1, 7 |
| strict-prefix method | 5.1, 5.2, 6.1, 10, 11.2 | 4.1, 5.1 | · | 1.2 |
| certificate | 1.4, 4, 5.1, 5.2, 5.4, 5.6, 6.1, 6.3, 7, 8.5, 8.6, 8.8 … | 1.2, 3.1, 3.2, 4, 4.1, 4.2, 4.4, 5.1, 5.3, 6, 8, 9 … | 3.1, 3.2 | · |
| Lean / Mathlib | 1.3, 2.1, 3, 4, 5.1, 5.2, 5.3, 5.4, 5.5, 5.6, 5.7, 5.8 … | 1.2, 3.1, 4.1, 4.2, 4.3, 5.1, 5.3, 5.4, 6, 7.1, 8, 9 … | 1.1, 3.1, 3.2 | 1.1, 5 |
| log-concavity | 3, 4, 6.4, 7, 8.3, 8.10, 9, 11.1 | 6 | 4 | 1.1, 4 |
| saturation | 3, 4, 5.6, 6.4, 7, 8.3, 8.8, 8.11, 8.12, 8.13, 8.14, 8.15 … | 4.2, 5.1, 6 | · | 1.1, 1.3 |
| Heisenberg group | 3, 5.8, 6.4, 8.9, 10 | 6 | · | 1.1 |
| Maker–Breaker game | 3, 5.8, 6.4, 7, 8.1, 8.7, 8.10, 8.11, 8.12, 8.13, 10, 11.1 … | 4.2, 5.1, 6 | · | 1.1 |
| OEIS | 2.3, 3, 5.2, 5.4, 6.2, 6.4, 7, 8.1, 8.2, 8.3, 8.5, 8.18 … | 1.2, 2.5, 5.2, 6, 7.3, 8 | 4 | 4 |
| findings register (FINDINGS.tsv) | 2.1, 8.3, 8.5, 8.14, 9, 10 | 1.2, 2.2, 3.1, 5.4 | 1.3, 2, 3.3 | 2.1 |
| bound zoo | 2.1, 5.2, 8.1, 8.2, 8.14, 8.16, 8.25, 9 | 1.2, 2.2, 3.1 | 1.2, 2 | · |
| portals | 8.16, 9 | 2.2, 3.1 | 1.2, 2 | · |
| zones | 8.16, 9 | 2.2, 3.1 | 1.2, 2, 3.4 | 5 |
| conflicts | 8.16, 10, 11.5 | 1.2, 2.2, 2.3, 5.4 | 1.3, 2, 5 | 2.1, 4, 5, 7 |
| errata | 5.4, 8, 8.2, 8.3, 8.4, 8.5, 8.9, 8.16, 8.17, 8.18, 8.20, 8.21 … | 2.2, 3.2, 4.2, 4.3, 5.4, 7.2 | 3.2 | 2.1, 3, 7 |
| handoff | 8, 8.3, 8.5, 8.21, 11.3, 11.5 | 2.1 | · | 2.1, 3, 5 |
| evidence labels | 2.1, 8.6, 8.21 | 1.2, 2.1, 2.2, 2.3, 5.2 | 1.2, 1.3 | 7 |
| register classes | 5.2, 5.5, 6.1, 7, 8.4, 8.27, 9, 11.5, 13 | 1.1, 1.2, 2.2, 2.3, 6 | 1.3 | 2.1 |
| novelty search / gate | 4, 7, 8.17, 8.22, 8.26, 9, 11.4, 12 | 2.5, 3.1, 6, 8, 9, 10 | · | 1.3, 5 |
| reproducibility | 4, 6, 8.15, 9, 11.5 | 4.1, 7, 7.1 | · | · |
| manifest / SHA-256 | 8.3, 8.16, 8.17, 8.18, 8.19, 8.21, 8.22, 8.23, 8.25, 8.26, 8.27, 9 … | 3.1, 4.4, 5.4, 7.1, 7.2, 8 | 2 | 5 |
| fixed-point CI check | 8.3, 8.24, 9 | 2.2, 3.1, 8, 9 | 2 | 5 |
| seat (AI lane) | 1.3, 2.1, 2.3, 4, 5.2, 5.3, 5.4, 5.5, 5.7, 8, 8.3, 10 … | 1.2, 1.3, 2.1, 2.2, 3.1, 3.2, 4.4, 5.1, 5.2, 5.3, 5.4, 7.2 … | 1.1, 2, 3.3, 3.4 | 2.1, 3, 4, 5 |
| owner-only actions | · | 2.2 | · | 2.1, 7 |
| licence (Apache-2.0) | 8.5, 8.26, 10, 13 | 2.1, 7.3, 9 | · | 4 |
| risk | 11, 11.4, 12 | 5.3 | 1.2 | 5 |
| threats to validity | 8.21, 8.23, 12 | 8 | · | · |
| falsification | 8.13, 8.21, 8.22, 11.6 | 2.4, 3.1, 6 | · | · |
| peer review (absence of) | 2.1, 5, 5.2, 5.3, 7, 8.3, 8.18, 8.20, 8.26, 8.27, 11.4, 13 | 1.2, 4.2, 4.3, 8, 9 | 3.1, 3.2, 3.3 | 5 |
| AI use and disclosure | 1.3, 2.1, 5.5, 8.1, 8.22, 10, 11.4, 11.5, 11.6, 11.7, 12, 13 | 1.2, 1.3, 2.1, 3.1, 5.2, 5.3, 8, 9, 10 | · | 5 |

Subject index: the numbered sections of each paper whose text matches
the term (P3 itself excluded). Generated by `tools/navigator.py`.

# 8 Conclusions of the series

1.  **Erdős \#142 is open**, for every $`k\ge3`$. Nothing in the series
    changes that. The best upper bound for $`r_3`$ comes from analytic
    density-increment arguments that no finite computation models (\[P1,
    §2\]).
2.  **The new results are finite or method-level**, and they are useful
    as context: exact bounded-difference densities, relaxation values,
    and three theorems tying the ladder to $`r_3`$, including that no
    power law fits (\[P1, §§5–7\]).
3.  **The evidence is machine evidence.** Certificates are checked
    exactly by separate programs and in CI; this makes the claims
    falsifiable and reproducible, but common-mode AI error is not
    excluded, and no human has refereed them (\[P2\]).
4.  **The atlas’s structure is now explicit**: classes, labels, owners,
    cross-references and dependencies are generated from the registers
    (\[P4\]).
5.  **The record of errors is complete as far as we know**, and it is
    kept: every erratum, conflict and gap has a row, a status and an
    owner (\[P5\]).
6.  **What would change the picture** is outside the atlas: a human
    reading of P1 and P2, settling whether fixed-level Lasserre/SDP
    relaxations stay linear $`\Omega(N)`$ or reach $`o(N)`$ (the linear
    Sherali–Adams half of Q7 is already kernel-proved to stay
    $`\Omega_{k,t}(N)`$), and the owner-only archival steps.

# References

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-bloomsisask2023b" class="csl-entry">

Bloom, Thomas F., and Olof Sisask. 2023. “An Improvement to the
Kelley–Meka Bounds on Three-Term Arithmetic Progressions.”

</div>

<div id="ref-elsholtzroth2026" class="csl-entry">

Elsholtz, Christian, and Arnd Roth. 2026. “A Tower of Reducible Sets and
New Lower Bounds for Three-Term Progression-Free Sets in
$`\mathbb{F}_p^n`$ and in the Integers.”

</div>

<div id="ref-kelleymeka2023" class="csl-entry">

Kelley, Zander, and Raghu Meka. 2023. “Strong Bounds for
3-Progressions.” In *2023 IEEE 64th Annual Symposium on Foundations of
Computer Science (FOCS)*, 933–73.
<https://doi.org/10.1109/FOCS57990.2023.00059>.

</div>

<div id="ref-raghavan2026" class="csl-entry">

Raghavan, Rushil. 2026. “Improved Bounds for 3-Progressions.”

</div>

</div>
