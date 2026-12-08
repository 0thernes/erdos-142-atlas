# Open Problems, Errata and Risk Register for Erdős #142 and Its Atlas: A Research Agenda

*Erdős #142 Atlas paper series, P5 (atlas release v0.24.0)*

Alexander S. Donahue (0thernes), maintainer  
Independent researcher (no institution); ORCID 0009-0006-8168-9648  
Drafted by the Grok seat (an AI system) of the multi-seat Erdős #142 atlas  
Not peer-reviewed  
License: Apache-2.0 (repository); OEIS data CC BY-SA 4.0

7 December 2026 (US Pacific, UTC−8)

## Abstract

**In brief.** Everything that is still open, wrong or risky, written as a research agenda: open mathematical questions with what is known, every erratum with its status, every conflict between seats with its decision, and the risks to the evidence. Nothing here is hidden or closed by fiat.

This paper collects, in one place, everything that is open, wrong, uncertain or risky about Erdős Problem #142 and about the atlas that studies it, and turns it into a research agenda. It has two halves. The mathematical half lists the open questions (fifteen, from #142 itself to small exact values), ranks them by what a resolution would change, and proposes concrete next steps. The register half reports the state of the atlas's error and issue register at release v0.24.0: 33 sweep items, 34 consolidated errata, 53 distinct conflicts, 777 findings rows and 8 owner-only actions. At v0.3.7 the register had 29 sweep items, 16 errata and 39 conflict rows not closed (six of them counted twice); at this build 3 sweep items, 0 errata and 0 conflicts are open, and the rest are either closed (fixed, or decided with a recorded reason) or handed off to the lane that owns the file, with the correction already recorded. The paper states every decision taken on a dilemma or conflict, and why. Nothing is deleted; every closed item keeps its row.

**Keywords:** open problems; research agenda; errata; risk register; Erdős problems; arithmetic progressions; research integrity.

**MSC 2020:** 11B25 (primary); 11B30, 90C05, 68V15 (secondary).

# 1 Mathematical agenda

## 1.1 The open questions

The fifteen questions of \[P1, §11\] are restated here with an
assessment of what an answer would change and a first step. “Impact” is
a judgment, not a measurement.

| tier | id | question | impact of an answer | first step |
|----|----|----|----|----|
| A | Q1 | an asymptotic formula for $`r_k(N)`$, any fixed $`k\ge3`$ | solves \#142 | out of reach of every method in the atlas; follow the density-increment literature (Kelley and Meka 2023; Bloom and Sisask 2023; Raghavan 2026) |
| A | Q11 | $`r_3(N)/r_4(N)\to0`$? | answers Erdős’s ratio question for $`k=3`$ | Identify a specific index. Published inputs give a positive upper-density set of small ratios for some $`3\le j\le4096`$. \[P1, Cor. 5.9\] |
| A | Q7 | does a fixed level of Sherali–Adams or Lasserre give $`o(N)`$ on $`H_k(N)`$? | a “no” (integrality gap) would show that bounded-level relaxations cannot reach \#142 | **Sherali–Adams, ENTIRE CLOSED HALF-PLANE $`k \ge \max(3, r + 1)`$ of Lasserre/SoS, AND sub-diagonal cap-set $`\Omega(N^{3/4}) > N^{2/3}`$ settled (`proof-checked`, 6 kernels):** `SheraliAdamsBarrier`, `SheraliAdamsHierarchyBarrier`, & `RookFolnerSA` prove $`\mathrm{SA}_t(H_k(N))=\Omega_{k,t}(N)`$ ($`\forall k\ge3, t\ge1`$); `Lasserre2LinearBarrier` / `Lasserre2Sharp10` ($`N/10`$), `HigherOrderLasserreBarrier` ($`k\ge 2r`$ at $`2/7`$ & $`k\ge r+2`$), and `CriticalLasserreLinearBarrier` (critical diagonal $`k = r + 1`$ for all $`r \ge 3`$ + `palomar_critical_lasserre`) seal $`L_r^+(H_k(N)) = \Omega_{r,k}(N)`$ for EVERY $`r \ge 1, k \ge \max(3, r + 1), N \in \mathbb{N}`$; and `Lasserre3CapSetBarrier` (`palomar_capset_l3`, 6 kernels) breaks strictly past $`N^{2/3}`$ on $`H_3(\mathbb{F}_3^n)`$ to $`L_3^+(H_3(\mathbb{F}_3^n)) \ge \frac{1}{13} N^{3/4} > N^{2/3}`$ ($`\forall n \ge 28`$, $`\ge \frac{1}{698} N^{3/4}`$ all $`n`$). Lifting $`L_3(H_3(N))`$ above $`\Omega(N^{2/3})`$ on $`[0, N)`$ or lifting $`L_3(H_3(\mathbb{F}_3^n))`$ above Ellenberg–Gijswijt’s $`2.756^n`$ remains open |
| B | Q5 | decay rate of $`\beta_3(D)`$ | ties the bounded-difference model to $`r_3`$ quantitatively | prove a two-sided bound sharper than \[P1, Thm 5.5\] |
| B | Q6 | $`\lim U(N)/N`$ for round-2 Sherali–Adams | quantifies the strongest relaxation computed | **CLOSED (`proof-checked`, v0.17.0–v0.23.0):** two independent Lean proofs (`SA2ExactLimit`, `SA2ExactSixThirteenths`) prove $`\lim U_{\mathrm{full}}(N)/N = 6/13`$; `SAHierarchyExact` proves all-$`k`$ $`\mathrm{SA}_1`$; `RookFolnerSA`, `SAFrontierExact`, `SA2ExactLadderExt`, `RookFolnerExactExt`, & **`SA2UniversalAndK11Exact`** establish unbroken zero-gap $`\lim \mathrm{SA}_2(H_k)/N = R(k,2)`$ across all ten consecutive $`k \in \{3,\dots,12\}`$ (closing $`H_{11} = 910/1021`$ at $`M=33`$) plus world-record $`H_{14} = 2041/2224`$, universal all-$`k \ge 3`$ non-symmetric $`\mathrm{SA}_2(K_{k+2}^{(k)})/(k+2) = R(k,2)`$ and infinite prime-cyclic $`H_k(\mathbb{Z}/(k+2)\mathbb{Z})`$ family (6/6 kernels), and $`\mathrm{SA}_3(H_3)\in[8/21, 188/487]`$ |
| B | Q2 | is $`\beta_3(D)=\max_{P>D}\operatorname{cap}_3(\mathbb{Z}_P)/P`$ for $`D\ge13`$? | would reduce the ladder to cyclic caps | confirmed through **$`D=84`$** by exact $`\beta_3(52\text{--}64)=14/65`$, $`\beta_3(65\text{--}68)=14/69`$, $`\beta_3(69\text{--}84)=1/5`$ (`lean/Cutoff52Plateau.lean`, `lean/Cutoff65Plateau.lean`, `lean/Cutoff69Plateau.lean`); general proof and $`D\ge85`$ remain open |
| B | Q9 | infinitely many failures of top-coefficient log-concavity? | structural fact about AP-free families | **extended through $`N=100`$ (triple-verified C++/Zig/Rust, closing OI24) plus new quadruple-corroborated failure at jump $`N=104`$** ($`r_3(104)=28`$, $`268^2=71{,}824<76{,}618`$, $`\rho=0.9374`$); next: jump points $`N\ge111`$ |
| B | Q15 | a non-vacuous formal statement of \#142 accepted upstream | makes the problem formally well posed | revise the patch in `neon4-dossier/upstream-proposal/` |
| C | Q3, Q4 | $`\beta_3(52\text{--}90)`$, $`\beta_4(27\text{--}54)`$, $`\beta_5(25\text{--}26)`$, and $`\beta_6(7\text{--}11)`$ | bounded-difference densities | **Q3 (through $`D=84`$), Q4a, and $`k=6`$ through $`D=10`$ closed (`computer-assisted` + 5/6-kernel Lean), plus strict plateau breaks at $`k=3,4,5`$:** $`\beta_3(52\text{--}64)=14/65`$, $`\beta_3(65\text{--}68)=14/69`$, $`\beta_3(69\text{--}84)=1/5`$ (`Cutoff52/65/69Plateau`), $`\beta_4(27\text{--}34)=2/5`$ (`Cutoff27Plateau`), and $`\beta_6(7\text{--}10)=28/41, 277/412, 75/112, 17/26`$ + cyclic ceiling $`\le 2/3`$ (`RothEscapeCascade`, `HigherCutoffsFrontier`); **v0.21.0 strict breaks (`CutoffFrontierV021`, 6 kernels + C++20/Safe Rust exact visit parity):** $`17/91\le\beta_3(85\text{--}90)\le 5/26<1/5`$, $`21/55\le\beta_4(35\text{--}54)\le 5/13<2/5`$ (20 cutoffs within $`2/715`$), $`5/9\le\beta_5(25\text{--}26)\le 11/19<3/5`$, and $`13/20\le\beta_6(11)\le 15/23`$. Next: exact rational values inside these four brackets. |
| C | Q8 | $`L_2(n)`$ ($`n\ge18`$); $`L_3^+`$ versus $`L_2^+`$; rational $`L_2(17)=8`$ | finite SoS values | strict $`L_3^+(\mathbb{Z}_{13})<L_2^+(\mathbb{Z}_{13})`$ proved (`Lasserre3CyclicSOS`, Rust to $`p=23,29`$); interval $`L_2<0.400`$ ($`N=28,29`$) & cyclic $`p=41`$ gap proved (`lab/neon_spectral_sos/`); next: rational $`L_2(17)=8`$ and $`L_2(18)`$ |
| C | Q10 | $`\lim s_3(N)/\sqrt{N}`$; order of $`s_4(N)`$, $`s_5(N)`$, $`s_k(N)`$ | saturation constant | `PrimeBaseSaturation.k_ge_4_uniform_energy_lower` proves $`(N-\lvert A\rvert)^2\le 16\lvert A\rvert\max(E_{1,1}, E_{2,1})`$, `prime_k_plus_one_saturation` proves $`s_k((k+1)^t)\le(k-1)^t`$ ($`k+1`$ prime), and `PrimeBaseSaturation` proves $`s_5(43^t)\le 20^t < N^{4/5}`$; **`HigherKSaturation` (6 kernels)** proves universal prime-$`k`$ saturation $`s_p(p^t)\le (p-1)^t`$ ($`\forall`$ prime $`p\ge3`$, unlocking $`k=7,11,13,17,19,23`$), composite obstructions $`b\in\{8,9,10\}`$, and endpoint witnesses $`s_5(42)\le 18`$, $`s_6(35)\le 20`$ matching exact CaDiCaL censuses $`s_5(1\text{--}42)`$ and $`s_6(1\text{--}35)`$; `SaturationK4Exact` proves $`N\le\lvert S\rvert^2`$ versus $`2N\le 3\lvert S\rvert^2-\lvert S\rvert`$, LeanLRAT $`s_4(1\text{--}22)`$, and Zig $`s_4(1\text{--}46)`$ + 30/30 LRAT; next: sharpen $`s_4`$ exponent |
| C | Q12 | $`r_3(212)\in\{43,44\}`$ | one exact value | Ergezer’s hard pocket (Ergezer 2026); 43-site model verified (`model-replay.json`), 2 December 2026 128-subproblem C&C run undecided (0/128 cubes solved, `grok-dossier/lab/r3_212/cnc-20261202/`) |
| C | Q13, Q14 | Heisenberg $`H_m`$ ($`m>4`$), non-abelian & $`(\mathbb{Z}/4\mathbb{Z})^n`$; Maker–Breaker & Avoider–Enforcer $`k\ge4`$ | small structures | **Q13 ($`m=5`$, 11/11 order-64 abelian, 5-group staircase, AND complete 16-orbit central-$`N_8`$ order-64 classification) closed in Lean:** $`\alpha_4(H_5)=42`$, 11/11 order-64 abelian (`Order64AbelianComplete`), 5-group staircase `36,36,36,34,32` (`Order64CommutatorStaircase`), AND **6-kernel zero-LRAT `Order64Exponent4Classification`** partitioning all $`102{,}942`$ valid central-$`N_8`$ order-64 exponent-4 groups into 16 orbits (14 at 36 including $`4/4`$ rank-3 bounce refuting commutator-rank monotonicity, 2 rank-2 `#7`/`#11` at 34, 35-gap impossibility, pure-algebraic $`\mathrm{Twist}_2=34`$), plus $`D_{2n}/Q_{4n}`$ and order-16/32 atlases. **Q14:** $`k=3,4`$ Maker–Breaker all-$`N`$ + $`M_{\mathrm{MF}}(5)=28`$ ($`31\le M_{\mathrm{BF}}(5)\le36`$), AND **100% UNCONDITIONAL all-$`N`$ strict Avoider–Enforcer for both $`k=3`$ and $`k=4`$** (`AvoiderEnforcerOscillation` + 8-shard **`AvoiderEnforcerK4Unconditional`**: zero external hypotheses!). Next: exact $`\alpha_4((\mathbb{Z}/4\mathbb{Z})^4)`$, $`H_7`$, exact $`M_{\mathrm{BF}}(5)`$, and $`k\ge 5`$ AE oscillation |

Open mathematical questions, ranked within three tiers. Q-numbers follow
\[P1\].

## 1.2 Problems with the methods

The atlas’s methods have four structural limits (\[P1, §11\]): finite
data cannot decide an asymptotic (P1); relaxations are weak by design
(P2); the strict-prefix state count grows fast (P3); and the shared
machine limits memory (P4). The agenda above respects them: tier A
questions are not computational, and the computational questions of
tiers B and C are useful as context, not as progress on Q1.

## 1.3 Blind spots of the literature search

The novelty search did not cover MathSciNet, zbMATH, non-English
literature, theses or conference abstracts (G1). Multidimensional
analogs, polynomial progressions and the finite-field analog are
mentioned but not studied (G2). For $`k\ge5`$, unrestricted $`r_k(N)`$
and bounded-difference cutoffs $`\beta_k(D)`$ remain finite-only beyond
Leng–Sah–Sawhney, although Editions 6.0–7.0 add all-$`N`$ theorems for
$`\mathrm{SA}_1(H_k(N))`$, $`\mathrm{SA}_2(H_5(N))/N\to 52/73`$,
infinite sub-$`N^{4/5}`$ saturation $`s_5(43^t)\le 20^t`$, general
$`k`$-AP Erdős–Selfridge and Avoider–Enforcer monotonicity, and the
all-period cyclic ceiling
$`\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3`$ (G3).

# 2 The register at this release

## 2.1 Summary

The register is generated by `grok-dossier/tools/make_open_issues.py`
from tracked inputs, and its categories are defined there: **closed**
means fixed, decided with a recorded reason, accepted, refuted or not
fixable; **handed off** means that the correction is recorded in the
register and the lane that owns the file must make the edit, because no
lane edits another’s files; **open** means owner-only, still running, or
not yet worked. Table 2 and Figure 1 give the counts.

| part               | items | closed | handed off | open | unknown | not closed at v0.3.7 |
|--------------------|-------|--------|------------|------|---------|----------------------|
| sweep items        | 33    | 19     | 11         | 3    | —       | 29                   |
| errata             | 34    | 29     | 5          | 0    | —       | 16                   |
| conflicts (unique) | 53    | 51     | 2          | 0    | —       | 39 (6 counted twice) |
| findings rows      | 777   | 389    | —          | 387  | 1       | 376                  |
| Alex-only actions  | 8     | 0      | 0          | 8    | —       | 8                    |

Register parts at this build against the v0.3.7 baseline. Closed =
fixed, decided with a recorded reason, accepted, refuted or not fixable;
handed off = correction recorded, owner lane must edit its own file.
Source: `grok-dossier/OPEN_ISSUES_REGISTER.md` inputs.

<figure>
<embed src="figures/fig_register.pdf" style="width:100.0%" />
<figcaption aria-hidden="true">Status of sweep items, errata and
conflicts at this build; the dashed bars are the numbers not closed at
v0.3.7. Source: register inputs.</figcaption>
</figure>

The findings register is a research register as well as an issue list:
most of its open rows are open questions, gaps and blindspots in the
mathematics, and many Grok rows are corrections that wait for the owner
of the base row (sweep item OI22). Its status vocabulary is the
register’s own (open, fixed, accepted, refuted, unknown), and no row is
closed here on its owner’s behalf. Table 2 reports unknown findings
separately. Table 3 breaks down the findings marked open by owner and
class. For the current disposition of earlier findings and their
supporting evidence, consult the [finding
dispositions](https://github.com/0thernes/erdos-142-atlas/blob/1cff550431a9232aa400c4fa75fb1f9cbbd16e93/docs/research/finding_dispositions.tsv).

| owner | blindspot | bug | concern | conflict | dilemma | error | gap | hole | issue | problem | total |
|----|----|----|----|----|----|----|----|----|----|----|----|
| Astra lane | 3 | · | 1 | 2 | · | · | 6 | · | · | 6 | 18 |
| Atlas owners (original register) | 20 | 2 | 24 | 5 | 6 | 4 | 57 | 7 | 25 | 1 | 151 |
| Grok | 9 | 2 | 13 | 10 | 1 | 43 | 25 | 4 | 36 | 14 | 157 |
| MCode lane | 3 | 1 | 2 | 7 | · | 8 | 5 | 1 | 3 | 4 | 34 |
| Neon lane | 2 | 1 | 1 | 1 | · | 8 | 6 | · | · | · | 19 |
| Shared (novelty gate) | · | · | · | · | · | · | · | · | 1 | · | 1 |
| Unattributed (shared scripts/gen_tables.py) | · | · | · | · | · | · | 7 | · | · | · | 7 |

Findings with status open, by owning lane and class. Source:
`FINDINGS.tsv`.

## 2.2 Sweep items

| id | class | status | owner | item | decision or next step |
|----|----|----|----|----|----|
| OI01 | bug | fixed | MCode lane; Neon lane (fixed by the own… | Build Standard A24 failed at b959f32 for two false-positive reasons: Neon’s single-line HTML paper embedded PNG figures as a base64 data URI that con… | None; see OI28 for the redaction script. |
| OI02 | error | fixed | Grok (repo-wide tooling) | repo.yaml declarations are stale or inaccurate: A02 ‘no badge ribbon’ and A21 ‘no ADR directory’ are both false (README.md:3 has four badges; docs/ad… | Fixed at v0.4.0: scripts/audit_build_standard.py declares A02 and A21 done with true notes and B02 done (pins, lock file, runner images); repo.yaml carries the same line… |
| OI03 | conflict | handed off | Astra lane | Astra’s white-paper exports still carry GR171’s superseded text ‘lim SA_R2(N)/N ≤ 0.47588195’ (white-paper/ERDOS_142_ATLAS.json:4192, ERDOS_142_ATLAS… | Correction recorded (GR196); Astra regenerates white-paper exports. Grok cannot edit Astra files. |
| OI04 | error | handed off | Google-AI lane; Astra lane; Neon/Antigr… | Errata E07, E08, E11 residual sentences in google-ai-search/IDEAS.md:135, DIGEST.md:24/30, and FIDELITY.md row 22 are fixed at v0.11.0; BehrendRoundi… | Corrections recorded (GR189, GR198); the Google-AI and Astra lanes edit their sentences. On Z: the owning lane already has uncommitted edits to google-ai-search/DIGEST.m… |
| OI05 | error | handed off | Codex/OpenCode lane; Neon/Antigravity l… | E10 and E19 residuals in lab/EXPERIMENTS_2026-11-30.md: line 9 carries the corrected P5.16 theorem (kernel-proved in OppositeRegime.lean and GrokProp… | Corrections recorded (GR184, GR198); the owning lane has uncommitted edits to lab/EXPERIMENTS_2026-11-30.md on Z:. |
| OI06 | issue | handed off | Neon lane | E21: Neon C18 updated at f7ae8aa to state s₃(N) ≤ 2 sqrt(N), and GrokThm517.sat3_le_two_sqrt (v0.11.0) kernel-proves s₃(N) ≤ 2 sqrt(N) over R for eve… | Correction recorded (GR185); Neon has uncommitted edits to neon4-dossier/CLAIMS.md on Z:. |
| OI07 | conflict | partly fixed | MCode lane | E22: MC25’s ‘nilpotent is harder than abelian’ reading depends on the control group at order 64: (Z/8)^2 gives 28 (harder than H($`Z_4`$) at 32), (Z/4… | Z_64 cyclic control is now closed at exact optimum 24/64 (double-independent: C++20 parity split and 78 AGL(1,Z_32) CaDiCaL RUP proofs verified by lab/sat/verify_rup.py,… |
| OI08 | error | handed off | Atlas owners (ATLAS.md, FRONTIER.md) | E26 and E27: ATLAS.md:17 and FRONTIER.md:23 treat Bloom-Sisask 1/9 (arXiv 2309.02353) as refereed; ATLAS.md:136 says the 5/41 exponent ’needs a prima… | Corrections recorded (GR187, GR188); the atlas owners have uncommitted edits to ATLAS.md on Z:. |
| OI09 | gap | fixed | Alex-only | Five overlapping white papers can diverge (Astra white-paper/, Neon neon4-dossier/paper/, MCode mcode-lab/WHITE_PAPER_Erdos142.md, the Opus research… | Alex decided (t14u): a five-paper suite with one MAIN WHITE PAPER. papers/suite/ holds P1 (canonical flagship, edition 3.0 of the Grok paper), P2 methods/verification do… |
| OI10 | dilemma | fixed | Owner lanes | The .gitignore negations added in v0.3.6 (!\*\*/results/\*.log, !\*\*/logs/\*.log, !lab/out/\*\*) exposed untracked evidence logs from other lanes in… | None for Grok. |
| OI11 | dilemma | handed off | Other seats (Opus/MSI) | The Z: working tree carries other lanes’ uncommitted edits (including Opus dossier edits). Grok commits by pathspec and never stages them. | Owner lanes commit or discard their own Z: edits. Grok never stages them. At v0.4.0 the Z: tree has 17 modified and 5 untracked files from other lanes, so Z: cannot fast… |
| OI12 | concern | alex-only | Alex-only | I: is read-only reference by Alex’s rule (t13u). No file on I: has a modification or creation time after 2026-11-30 09:49 PST. Writes between 06:16 a… | Alex keeps or removes the release copies on I:. |
| OI13 | blindspot | decided | Grok | Transcript search was unavailable during the I: check, so a Grok round before the current context cannot be ruled out as the author of an I: write fr… | Decision: accepted as a residual uncertainty. File times on I: match Astra’s 0.3.5 release to the minute; no Grok write is known. Recorded, not deleted. |
| OI14 | dilemma | decided | Alex-only | The path ‘I:\GH REPO CHECKLIST’ named in the instructions does not exist; the checklist used is I:\All GH Repos\Repo Checklist (build-standard v1.… | Decision (round-3 brief): the checklist folder is I:\All GH Repos\Repo Checklist; I:\WHITE PAPERS is I:\White Papers. |
| OI15 | blindspot | decided | Grok | I:\White Papers\Erdős 142 White Paper\Atlas editions holds 5,759 files (release copies) and the \_old\* folders hold older versions. They were inve… | Decision: accepted. The release copies on I: are outputs of the Astra lane, not standards; the standards (playbook, INDEX, HARDENING_LOG, CHANGELOG, build-standard, repo… |
| OI16 | bug | fixed | Grok; Astra lane | Id namespace collision: Grok’s seats/grok-results-ledger.tsv uses RV01-RV06 for its own results, while FINDINGS.tsv has Astra’s RV rows (RV05 = perio… | Fixed at v0.4.0: the Grok results ledger ids are GL01-GL06 (were RV01-RV06), and every Grok reference was updated; FINDINGS RV rows stay Astra’s. |
| OI17 | gap | fixed | Grok | Box jobs at the v0.3.7 cut: Grok’s round-2 Sherali-Adams run at N = 26 (sa_r2_cert.py 24 26) is still running and nothing is claimed for it. Grok’s t… | The N=26 job finished at 08:27 Manila on 1 Dec 2026; its certificate is verified by the Eshkol and Neon verifiers and recorded (GR203). The stopped N=87/88 top-coefficie… |
| OI18 | concern | decided | All seats | The box is shared by all agents; an earlier OOM killed an 11.4 GB job (GR179). The N=26 certificate job holds about 0.6 GB. | Decision: Grok box jobs run with a 4 GiB address-space limit (prlimit –as), nice 10 and one heavy job at a time (grok-dossier/README.md). Other seats are asked to do th… |
| OI19 | issue | fixed | Grok (decision delegated by Alex, t15u) | CI uses ubuntu-latest, windows-latest and macos-latest runner labels; the Build Standard’s B02 asks that no CI image be ‘latest’ where it can change… | Fixed at v0.4.0: every runs-on is pinned (ubuntu-24.04; matrix ubuntu-24.04, windows-2025, macos-15). The A25 audit check now accepts pinned Windows/macOS labels. Bump t… |
| OI20 | issue | fixed | Atlas owners (fixed by the owners) | B24 (verified implementation language) and B28 (controls and multiple seeds) were partial at b959f32. The owners closed them in f6a94a2 and 9924ab3:… | None. |
| OI21 | gap | decided | Grok (repo-wide); Alex-only | Repo-template files absent from the repo. Added this round: .github/ISSUE_TEMPLATE/question.yml, docs/index.md, docs/verification.md, docs/DATA_DICTI… | Decision: TEMPLATE.md, New-Repo and template-init are template-bootstrap files and do not apply to a research atlas. docs/privacy.md is added (no personal data collected… |
| OI22 | concern | handed off | Atlas owners | 126 Grok GR rows remain open in FINDINGS.tsv. Most target base rows that are unchanged: BOUND_ZOO B006 still prints exponent 5 (correction row B006R… | Corrections recorded as GR rows; base-row owners apply them. Grok does not edit base rows. |
| OI23 | issue | handed off | Atlas owners; Neon/Antigravity lane | README.md:121 and ATLAS.md:7 now date Raghavan’s preprint ‘Mar 2026 (v1; v3 May 2026)’ (arXiv 2603.27045). | Correction recorded (GR11); the atlas owners have an uncommitted README.md line 64 edit on Z:; ATLAS.md:7 is theirs. |
| OI24 | gap | decided | Grok; Neon lane | Top-coefficient log-concavity rows beyond OEIS A334187 (n ≤ 70). Rows 71-86 rest on Grok C apfree_count and Neon OpenMP; rows 87-100 are now verified… | Decision: rows 71-92 are computer-assisted (two counters to 86, one to 92). No priority wording is used anywhere; P1 says ‘priority unverified’. |
| OI25 | conflict | fixed | Alex (decision t14u); Grok applied it | Licence statements disagree. README.md ‘License and provenance’ says code MIT and text/docs CC-BY-4.0, but the only licence file is LICENSE (MIT), th… | Fixed at v0.4.0: Alex chose Apache-2.0 for the whole repository. LICENSE is the official Apache-2.0 text, NOTICE and REUSE.toml list the third-party terms (OEIS CC BY-SA… |
| OI26 | concern | alex-only | Alex-only | repo.yaml declares B44 (independent replication) and B45 (peer and red-team review) done. Every replication and review in the repo is by another AI s… | Human review needs a human reviewer (AX06). |
| OI27 | gap | decided | Grok | The Grok paper’s references are mechanically checked (30 entries resolved through Crossref or arXiv, refs_verified.json), but preprints cited for the… | Decision: standing procedure. refs.py is re-run for every edition; preprints stay labelled as preprints. |
| OI28 | bug | fixed | Grok (repo-wide tooling) | scripts/redact_akia_literal.py is now a no-op and would not reach the repo anyway: its OLD and NEW strings are identical (‘AKIA<redacted>’, apparentl… | Fixed at v0.4.0: the script walks the repository root through git ls-files, matches the token shape by regex, honours the .gitleaks.toml allowlist, reports by default an… |
| OI29 | gap | fixed | Astra lane; Grok | A second Sherali-Adams certificate at N = 26 landed upstream (lab/atlas_review_20261130/sa_N26.json, 1061 terms, upper bound 12353687/1000000, so U(2… | Compared: both certificates are for the pure linear round-two relaxation; Grok’s U(26) ≤ 12.3372457 is tighter than Astra’s 12.353687, and it improves the limit bound to… |
| OI30 | issue | handed off | Neon lane | WAVE7 and neon4-dossier outputs aligned at f7ae8aa/v0.11.0 to the exact gap-free N = 1..96 log-concavity census (70..92 + 93..96). | Correction recorded (E32); Neon states 70..92. |
| OI31 | error | handed off | Neon lane | Fixed at v0.4.0 across AGENTS.md, README.md, INDEX.md, SECURITY.md, row C13, and g1_consistency.py; Neon paper line 43 residual fixed at f7ae8aa (CC… | Fixed in all repo-wide licence lines at v0.4.0; residual in Neon’s paper line 43 (GR200). |
| OI32 | error | handed off | Astra lane; Neon lane | Upper-bound decimals rounded upward at f7ae8aa/v0.11.0 and superseded by the certified N=26 bound 123372457/260000000 = 0.47450945 (check_numbers.py… | Correction recorded (GR199); Astra and the update_wp_builder owner round upward. |
| OI33 | bug | fixed | Grok (shared generated file) | data/MANIFEST.sha256 at 9ca97a0 listed digests for 17 of its 24 lab/out files that did not match the committed bytes (for example lab/out/beta3.csv:… | Regenerate the data manifest whenever lab/out changes (just standard). |

Every sweep item with its register status and v0.4.0 decision. Source:
`grok-dossier/open_issues_sweep.tsv`, `grok-dossier/resolutions.tsv`.

# 3 Errata

Every erratum the atlas has recorded is listed in Table 5 with its
status at this release. Errata are never deleted; a fixed erratum keeps
its row. Across all 34 consolidated errata
(`grok-dossier/errata_status.tsv`), 28 are fixed (including E33 and
E34), 5 are handed off to external or archived seat files (E08, E22,
E24, E26, E27), and 1 is not recoverable from the fixed row (E20).

| id | recorded | status | owner | note |
|----|----|----|----|----|
| E01 | 0.3.5 | fixed | Atlas owners; MCode; Neon | priority for β₃(13..17), β₄(7..8), β₆(1..4) withdrawn; these are in Raff-Zeilberger 2009 (GR119) |
| E02 | 0.3.5 | fixed | Atlas owners; Neon | $`I_3`$ ‘extended to 52’ lies inside OEIS A051013 (to 80) (GR120) |
| E03 | 0.3.5 | fixed | MCode | cap₃(Z_n) values are in OEIS A304884 (GR121) |
| E04 | 0.3.5 | fixed | Atlas owners | A262347 reaches 140, not 108 (GR122) |
| E05 | 0.3.5 | fixed | Neon | Csajbók–Nagy theorem no longer labelled a new resolution; C18 relabelled and credited |
| E06 | 0.3.5 | fixed | Atlas owners | MYTHS M20 ‘order of magnitude unknown’ now marked TRUE |
| E07 | 0.3.5 | fixed | Google-AI lane; Astra lane; Neon/Antigr… | fixed at v0.11.0: google-ai-search/IDEAS.md:135 and DIGEST.md:24 explicitly mark the ripple refuted by P5.15; BehrendRounding.lean (v0.11.0) kernel-proves the full Behre… |
| E08 | 0.3.5 | handed off | Astra lane | residual: white-paper/ERDOS_142_ATLAS.md Gaussian/annulus search disclaimer (regenerated on rebuild; IDEAS.md & DIGEST.md now carry finite-scale disclaimer) (OI04) |
| E09 | 0.3.5 | fixed | Google-AI lane | GA rows cited before they existed (0c0638d) |
| E10 | 0.3.5 | fixed | Codex/OpenCode lane; Neon/Antigravity l… | fixed at v0.11.0: lab/EXPERIMENTS_2026-11-30.md:75 corrected to 555tery 2.219010 (EHPS 2.220039) (OI05) |
| E11 | 0.3.5 | fixed | Google-AI lane; Neon/Antigravity lane | fixed at v0.11.0: google-ai-search/FIDELITY.md row 22 contradictory ‘Not independently verified here’ tail removed (OI04) |
| E12 | 0.3.5 | fixed | Atlas owners | BOUND_ZOO NTB11 now prints 27^11 = 5,559,060,566,555,523 |
| E13 | 0.3.5 | fixed | Codex/OpenCode lane | twin sets: disjoint version now treated |
| E14 | 0.3.5 | fixed | Google-AI lane | FIDELITY row 14 gives the full list |
| E15 | 0.3.5 | fixed | Atlas owners | Salem-Spencer limit-point set \[1, 2^(log_3 2)\] stated |
| E16 | 0.3.6 | fixed | Grok | top-coefficient data credited to OEIS A334187 (rows n ≤ 70) |
| E17 | 0.3.6 | fixed | Grok | seat table changed without regenerating FINDINGS.tsv broke the register fixed point; regenerated |
| E18 | 0.3.6 | fixed | Grok (shared script, minimal edit) | scripts/make_standard_docs.py reads VERSION |
| E19 | 0.3.6 | fixed | Codex/OpenCode lane; Neon/Antigravity l… | fixed at v0.11.0: lab/EXPERIMENTS_2026-11-30.md:9 and google-ai-search/DIGEST.md:30 both carry the corrected P5.16 opposite-regime theorem (kernel-proved in OppositeRegi… |
| E20 | 0.3.6 | not fixable | Grok | E12 erratum text quotes the same integer twice; the original wrong value is not recoverable; E12 is fixed regardless |
| E21 | 0.3.6 | fixed | Neon lane | fixed at f7ae8aa & v0.11.0: neon4-dossier/CLAIMS.md C18 states s₃(N) ≤ 2 sqrt(N), and GrokThm517.sat3_le_two_sqrt kernel-proves s₃(N) ≤ 2 sqrt(N) over R for all N ≥ 1 (O… |
| E22 | 0.3.6 | handed off | MCode lane | MC25 reading control-dependent at order 64; Z_64 control now closed at exact 24/64 with complete 11/11 abelian census in lab/z64_control/ and lean/Order64Abelian.lean (O… |
| E23 | 0.3.6 | fixed | Grok | grok-dossier/README.md ‘nothing was pushed’ line replaced |
| E24 | 0.3.6 | handed off | Grok; Astra lane | fixed in Grok files; Astra exports still print 0.47588195 (OI03, GR196) |
| E25 | 0.3.6 | fixed | Grok | guessed Kelley-Meka DOI caught before publication; Crossref DOI used |
| E26 | 0.3.6 | handed off | Atlas owners | ATLAS.md:17 and FRONTIER.md:23 treat Bloom-Sisask 1/9 as refereed (OI08) |
| E27 | 0.3.6 | handed off | Atlas owners | ATLAS.md:136 5/41 source is the 1/9 note’s remark after Lemma 6 (OI08) |
| E28 | 0.3.7 | fixed | Atlas owners; Neon lane | fixed at v0.4.0 in AGENTS.md, README.md, INDEX.md, SECURITY.md and row C13; Neon paper line 43 residual fixed at f7ae8aa (CC BY-SA 4.0 throughout) (OI31, GR199) |
| E29 | 0.3.7 | fixed | Astra lane; Neon lane | fixed at f7ae8aa & v0.11.0: upper-bound decimals rounded upward and superseded by 123372457/260000000 = 0.47450945 (OI32, GR199) |
| E30 | 0.3.7 | fixed | Owner of scripts/audit_build_standard.py | fixed at v0.4.0: audit driver and repo.yaml declare A02, A21 and B02 done (OI02) |
| E31 | 0.3.7 | fixed | Owner of scripts/redact_akia_literal.py | fixed at v0.4.0: redaction script rewritten (repo root, regex, dry run by default) (OI28) |
| E32 | 0.3.7 | fixed | Neon lane | fixed at f7ae8aa: WAVE7 and neon4-dossier outputs aligned to exact gap-free N = 1..96 log-concavity census (70..92 + 93..96) (OI30) |
| E33 | 0.9.0 | fixed | Opus/Antigravity lane; Grok | GrokU.lean:51 restricts ap2Val to intra-AP pairs {u,v} ⊆ {a,b,c}, so GrokU.U N ≥ 4N/7 for all N and GrokU.U 17 \< 17/2 is false; kernel-proved and repaired via GrokU.UFul… |
| E34 | 0.15.0 | fixed | Antigravity/Neon lane | lean/SA2DualSoundness.lean SA2Feasible omitted degree-3 pair-lifted ap2 inequalities, admitting (D=7, y1=4, y2=2, y3=0) for all N so CertifiedSA2Blocks SA2Upper → False… |

Consolidated errata and their status. Source:
`grok-dossier/errata_status.tsv`.

The paper-level errata of the main white paper (P-1 to P-7) and edition
updates (U-1 to U-61) are in \[P1, §8\].

# 4 Conflicts, dilemmas and the decisions taken

At v0.4.0 the maintainer asked for every dilemma and conflict to be
decided rather than left open (owner instruction of 1 December 2026,
Manila). Each decision is recorded with its reason in
`grok-dossier/resolutions.tsv`; the conflict rows themselves are not
edited, and the register shows the source status next to the register
status. A decision can be reopened by a later row. Where a decision
implies an edit to another lane’s file, that edit is listed as a
residual in the decision text.

| type           | closed | handed off | open | total |
|----------------|--------|------------|------|-------|
| citation       | 2      | 0          | 0    | 2     |
| convention     | 8      | 1          | 0    | 9     |
| definition     | 1      | 0          | 0    | 1     |
| label          | 1      | 0          | 0    | 1     |
| logic          | 3      | 1          | 0    | 4     |
| method         | 1      | 0          | 0    | 1     |
| provenance     | 1      | 0          | 0    | 1     |
| range          | 3      | 0          | 0    | 3     |
| range/strength | 2      | 0          | 0    | 2     |
| revision       | 1      | 0          | 0    | 1     |
| status         | 3      | 0          | 0    | 3     |
| status/range   | 1      | 0          | 0    | 1     |
| strength       | 7      | 0          | 0    | 7     |
| value          | 15     | 0          | 0    | 15    |
| version        | 1      | 0          | 0    | 1     |
| witness        | 1      | 0          | 0    | 1     |

Conflict rows (unique ids) by type and register status at this build.
Sources: `seats/CONFLICTS.tsv`, `seats/grok-google-ai-conflicts.tsv`,
`grok-dossier/resolutions.tsv`.

| id | type | register status | decision |
|----|----|----|----|
| C01 | range/strength | decided | Keep both: the paper headline is paper-only; the Lean bound is kernel-checked and weaker than the headline but stronger than Green-Tao (k=4) and LSS (k≥5). See CP04. |
| C02 | status | decided | Keep both: the informal problem is open; the formal statement exists in Lean with answer := sorry. |
| C06 | strength | decided | No D-flow exponent is claimed anywhere; the D≤13 fit cannot discriminate (AGENTS.md). Extend D before any claim. |
| C07 | logic | decided | The Lean answer := sorry is the open problem, not a defect; the formula-class and vacuity proofs bound what a meaningful answer is. |
| CP01 | status | decided | Lower label wins (MERGE_PROTOCOL 3): Raghavan 1/6 is ‘reported’ until a human digest of v3. Residual: B03’s label in scripts/gen_tables.py (atlas owners). |
| CP02 | value | decided | Grok G5 is right: liminf 1 and limsup 1.548563 are both correct and the limit set is the whole interval, so ‘two limits’ should read ‘liminf/limsup’. Residual: C26 wording (atlas owners). |
| CP03 | strength | decided | D1 is a reformulation of O-C1 via the sandwich β(D) ≤ δ($`L_D`$) ≤ (1+D/$`L_D`$) β(D); D-flow numerics are not independent evidence for O-C1. |
| CP04 | strength | decided | State the strength lattice: paper-only headline \> OpenAI Lean bound \> LSS (k≥5) and Green-Tao (k=4). |
| CP05 | convention | decided | Tier by artifact: kernel-checked Lean statements are tier P for what they prove; AI-generated prose is tier S or W and labelled AI-generated. |
| CP06 | convention | decided | AGENTS.md (ten classes, nine labels) wins inside the repo; P2 section 3 carries the crosswalk to the playbook’s six classes. |
| CP07 | convention | decided | Score only post-dedupe canonical claims; seat charters’ fixed points apply after dedupe. |
| CP08 | convention | handed off | seats/MERGE_PROTOCOL.md text should match the file header and the passes actually listed; protocol owners edit it. |
| CP11 | range | decided | C04 is restricted to in-repo archives: external DRAT/LRAT certificates exist (Ergezer 2606.04016), and Grok’s DRUP logs are in the repo. |
| CP13 | strength | decided | ‘Commutation of the three flows’ is a metaphor except the N/D sandwich, which is a theorem. |
| CP14 | range | decided | Keep both move orders (Maker-first 5, Breaker-first 10 for k=3) and add k=4 (13, 17). |
| CP15 | convention | decided | Pin formal-conjectures to the upstream SHA d0fda09, not the fork commit b33be91. Residual: the pin lines in FORMALIZATION.md/ATLAS.md (owners). |
| CP16 | strength | decided | Cite Raghavan Theorem 1.4 ((log log N)^{-1/6}); the abstract form is weaker. |
| CP17 | strength | decided | Cite Cao Theorem 1.4 (exp(O((log k)^6 log log k))); the abstract form is weaker. |
| MCC01 | status/range | decided | Not a mathematical contradiction: β₃(D)=8/27 for 19≤D≤26 rests on the Neon solver, an independent Rust verifier and a C++ check (computer-assisted); the canonical lab’s own D=19 run failed. ATLAS 3.3… |
| MCC03 | convention | decided | Same words, different objects: O’Bryant’s $`r_{k,D}`$ is not the difference-bounded quantity; reserve αₖ,D} for the latter (P3 notation table). |
| CP18 | label | decided | Relabel the state identity ‘derived’ (ATLAS 3.5 proof); residual label edits are the owners’. |
| CP19 | logic | fixed | lab/dedupe.py now reads seats/CONFLICTS.tsv (read_conflict_register). |
| CP20 | convention | fixed | Fixed at v0.3.6: .gitignore un-ignores evidence logs. |
| CP21 | convention | fixed | Fixed at v0.3.6: just clean removes caches only. |
| CP22 | value | decided | Closed by derivation (GR90): cap₃(Z_p)/p ≤ 8/27 \< 6/19 for p ≥ 20. Residual: the mcode white-paper sentence (MCode lane). |
| CP24 | version | fixed | Tags v0.3.5, v0.3.6, v0.3.7 and v0.4.0 exist with GitHub Releases; VERSION is 0.4.0. |
| CP25 | value | decided | Grok’s resolution adopted: A3 is refuted at the construction level; T4 stays open. Residual text: Google-AI lane (edits pending on Z:). |
| CP26 | citation | decided | Describe EHPS from the paper; the digit-weight search is an unrelated idea. Residual text: Google-AI lane. |
| CP27 | value | decided | Relabel \#6 as answered asymptotically; keep the exact disjoint values. Residual text: Google-AI and Codex lanes. |
| CP28 | logic | decided | Drop the caution: the order of magnitude of r₃ is unknown. Residual text: Google-AI lane. |
| CP29 | status | decided | Upgrade to verified (status fetched, text matches). Residual text: Google-AI lane. |
| CP30 | provenance | decided | Repoint ‘GA01-GA10’ to GR88, GR97-GR118. Residual text: Google-AI lane and Astra appendix. |

Every conflict whose source row is not closed, with its recorded
decision. Sources: conflict files, `grok-dossier/resolutions.tsv`.

**Dilemmas decided at this release** (from the sweep):

- *Which paper is canonical* (OI09): the owner decided; P1 of this
  series is the main white paper.
- *CI runner pinning* (OI19): decided by the Grok seat on the owner’s
  delegation; images pinned.
- *License* (OI25): the owner chose Apache-2.0 for the whole repository;
  OEIS data keep CC BY-SA 4.0.
- *Residual uncertainty about early writes to the read-only standards
  drive* (OI13): accepted and recorded.
- *Box job memory* (OI18): Grok jobs run under a 4 GiB limit; other
  seats asked to follow.
- *Priority wording for log-concavity rows 71–92* (OI24): no priority
  claim is made.

# 5 Risks

| id | risk | likelihood | impact | mitigation in place | residual |
|----|----|----|----|----|----|
| K1 | common-mode AI error in generators and verifiers | M | H | separately written verifiers, exact arithmetic, kernel checks (\[P2, §5\]) | no human has checked any argument |
| K2 | false novelty | H | M | logged searches; novelty gate | MathSciNet/zbMATH not searched; six past failures |
| K3 | unrefereed inputs | M | M | conditional statements; refereed fallback stated | Raghavan, Bloom–Sisask, Ergezer and Elsholtz–Roth (lower-bound constant, 30 November 2026) are preprints |
| K4 | social-media sources | L | L | cited only for public remarks | — |
| K5 | single implementations | M | M | marked in every table | $`D=18`$ lab value and isolated numeric SDP runs (LC rows $`N=87\text{--}100`$ are now triple-verified and all 11/11 order-64 abelian groups are Lean + 345-LRAT verified) |
| K6 | shared-repository hazards (concurrent edits, drift of generated files) | H | M | fixed-point CI; pathspec commits; handoffs | prose and secondary manifests are not fixed-point checked |
| K7 | timestamp drift across time zones | M | L | ordering by commit hash | mixed US Pacific / Manila headings |
| K8 | id collisions across registers | M | M | renamed Grok ledger ids (OI16) | C01–C08 and Neon C-ids collide (GR202) |
| K9 | uncommitted edits in the maintainer’s working tree block fast-forward and can conflict with pushed fixes | H | L | agents never stash or commit another lane’s files | owner lanes must commit (OI11) |
| K10 | no DOI or external archival identifier yet (unsigned tags are intentional per Build Standard R1 / Playbook v1.3 Finding 5) | certain | M | build-provenance attestation of release checksums + SHA-256 manifests | owner actions AX01–AX04, AX09 |

Risk register. Likelihood and impact are judgments (L = low, M = medium,
H = high).

# 6 What only the owner can do

| id | action | why only the owner |
|----|----|----|
| AX01 | DOI and Zenodo deposit for v0.4.0 and the five-paper suite (metadata ready in .zenodo.json) | needs Alex’s Zenodo account |
| AX02 | Software Heritage SWHID for the release | needs Alex to trigger archival or approve it |
| AX03 | ORCID works entry linking the release (the ORCID iD 0009-0006-8168-9648 is now in CITATION.cff) | needs Alex’s ORCID login |
| AX04 | OpenTimestamps or other trusted timestamp of the release manifest | Alex’s choice of service |
| AX06 | Human expert review and arXiv endorsement | needs a human reviewer |
| AX07 | Email to Raghavan about Theorem 1.4 / Kıral note (GR12) | draft exists, unsent; sending needs Alex’s explicit approval |
| AX08 | Keep or remove the release copies on I: written by the Astra lane (OI12); the canonical-paper choice is made (P1 of papers/suite, OI09) | owner decision |
| AX09 | Cryptographically signed release tags (GPG or SSH signing of v0.4.0 and later tags) | needs Alex’s own signing key; agents never create or use signing credentials. Tags are annotated and unsigned; the release workflow attests SHA256SUMS with GitHub build provenance instead |

Actions only the owner can take. Source: `grok-dossier/alex_only.tsv`.

# 7 Conclusion

The register tracks mathematical questions and project actions
separately. The research findings include 387 open rows. The workflow
register lists 3 open sweep items, 0 open errata and 0 open conflicts.
The owner-only register lists 8 actions. Tables 2 and 3 give the
denominators and the categories. The asymptotic problem, the existence
of a defect-exponent limit and the asymptotic power of fixed-level
Lasserre/SDP relaxations (beyond proved linear Sherali–Adams
$`\Omega_{k,t}(N)`$ and $`L_2(H_3(N))\ge N^{2/3}/2`$) remain open. The
primary mathematical claims in \[P1\] retain their individual proof and
verification labels.

# References

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-bloomsisask2023b" class="csl-entry">

Bloom, Thomas F., and Olof Sisask. 2023. “An Improvement to the
Kelley–Meka Bounds on Three-Term Arithmetic Progressions.”

</div>

<div id="ref-ergezer2026" class="csl-entry">

Ergezer, Mehmet. 2026. “Witness-Split + Window-Cardinality Refinement
for $`r_3(N)`$: Architecture, Empirical Results, and a Structural Hard
Pocket.”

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

# Appendix A. Artifact digests

These SHA-256 values identify Git blob bytes at source commit
`1cff550431a9232aa400c4fa75fb1f9cbbd16e93`. The source commit identifies
the input artifacts for this rendering.

**Register inputs.**

- `grok-dossier/open_issues_sweep.tsv`  
  `d15720b82848461f94680ce3119e413bb28d6614f5a62707bf3ca848ff6b5934`
- `grok-dossier/errata_status.tsv`  
  `21c11b73c8dc42fc5d65eaa4bc25e41fbf239e67b4c1d48be7bc2a6c1b2cda8d`
- `grok-dossier/alex_only.tsv`  
  `d3bb6922bf46b49cc79ab7412eced0a3e07a2f4ce0ffc62961e004cef8458841`
- `grok-dossier/resolutions.tsv`  
  `17f8ee1442202d1af46451d462ab178383e82d9c8303e6b2b22cf3f9e021cc32`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `FINDINGS.tsv`  
  `6514ce462e77177b7cbb22d67d32ff42bf8af371efe51e324728ce73f522ca30`

**Generators.**

- `grok-dossier/tools/make_open_issues.py`  
  `98dd05818312bd6e3c418b7068d60fe7e84e33c2c9c6577ffca95fb67e190159`
- `papers/suite/tools/suite_data.py`  
  `3aabf6c12330ebc785f7b64630b4e71c77d7a1ae0b829efc50645f109a09337f`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`,
`Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with
`python papers/suite/build.py`.
