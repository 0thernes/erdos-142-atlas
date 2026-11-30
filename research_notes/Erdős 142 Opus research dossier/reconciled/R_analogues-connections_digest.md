AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, cluster reconciler "analogues-connections"), 2026-11-30 PT.

# Analogues and connections: reconciled digest (cluster AC)

## 1. Scope, inputs, method

**Scope.** Analogues of r_k(N) (cap sets and F_p^n, Z/NZ, Z_4^n, function fields, corners, multidimensional and polynomial Szemerédi, Sárközy-type problems, Sidon, B_h, sum-free sets, sunflowers, Ramsey) and the "portals" from r_3/r_k to other fields (removal lemmas, property testing, communication complexity, matrix multiplication, van der Waerden numbers, primes, ergodic theory, DHJ, coding, fine-grained algorithms).

**Inputs read in full** (paths relative to the project root, folder `research_notes/Erdős 142 Opus research dossier/`): `06_analogues_comparative_landscape.md`, `07_connections_portal_tunnels.md`, `V_analogues.md` (76 claims), `V_connections.md` (50 claims), `00_user_playbook_standards.md` (§0, §(a)), `90_completeness_critique.md` (all; the items on these topics are linked), `91_subproblems_attack_plans.md` (keyword search; SP-08, 12, 19, 20, 32, 36–44, 53, 54 and the traps read in full). **Consulted for later evidence:** notes 21–24 and `V_extra-*` ledgers (keyword search), `V_k3-lower.md` rows V11, V18, V19 and omissions, `V_k3-upper.md` rows V02, V03, V12. `FINDINGS.tsv` (another model's file) was read only as a source of leads (GR07, GR15, GR16, GR53).

**Outputs** (same folder, `reconciled/`): `AC_claims.csv` 219 rows; `AC_gaps.csv` 118; `AC_conflicts.csv` 51; `AC_nulls.csv` 45. IDs below are `AC-C-nnn` (claims), `AC-G-` (gaps), `AC-X-` (conflicts), `AC-N-` (nulls).

**Method.** Each ledger row became a claim row with the ledger verdict applied (corrected statements are canonical; refuted ones keep the original text). Duplicates across the two ledgers were merged under one dedup key (LSS; Linial–Shraibman; Green's corners; JLLOS; Raghavan; the CLP survey items). Headline claims that no ledger checked got `not-checked` rows (66). The cross-cutting resolutions C1–C22 were applied; where my inputs disagreed with them or with each other I recorded a conflict instead of choosing silently. Evidence order: primary source read today > exact recomputation > ledger verdict > later note > earlier note > other models' files.

**Spot checks today (6), all against primary sources:** (1) JLLOS arXiv HTML 2504.07006v2 (Thm 1.1 exponent 1/600; F_2^n 1/178; BMZ corners 1/1200; five authors); (2) Croot–Lev–Pach arXiv HTML 2408.02328v1 (prints C = 2√(log(24/7)·log 2) < 2√(log 4): a log-base slip); (3) Hunter arXiv:2507.05231v1 abstract (C_new = 1/(4 log₂(4/3)) printed as "≈ 1.6601"; corner-based); (4) Karingula–Lovett arXiv:2609.27044v1 abstract (maximal slice rank for k ≥ 4); (5) Fan–Lott arXiv:2610.07765v2 abstract (N·exp(−c√(log N log log N)); van der Corput barrier); (6) Tao's cap-set page `constants/4a.md` at commit 8c59cdcfbb (27 Nov 2026 UTC). Numbers used in the digest were recomputed with Python 3.12.

**Tool failure.** Firecrawl had no credits on 2026-11-30 (AC-G-064, AC-N-045); the checks were done through the arXiv API, arXiv HTML and raw GitHub instead. erdosproblems.com was not fetched (robots.txt), so every statement about its pages rests on earlier ledgers.

**Deviation from 00 §(a):** the extra claim tag `documentary` (a claim about what a source says or a page shows), as the shared rules allow.

**Tag legend:** [PR] refereed proof · [PP] proof in an unrefereed preprint · [AI] AI-assisted or non-arXiv, unrefereed · [DOC] documentary · [DER] derived in this dossier, unreviewed · [HYP] heuristic or speculation · [NUM] numerical.

## 2. Canonical corrected picture

### 2.1 The comparative map (corrected version of 06 §7)

δ = log(|G|/r(G)) is the deficiency. "Claimed" means unrefereed.

| Setting | Best upper bound | Best lower bound | Limit / asymptotic status | Mechanism | Claims |
|---|---|---|---|---|---|
| [N], 3-AP | refereed N·e^{−c(log N)^{1/12}} (Kelley–Meka, FOCS 2023) [PR]; preprint N·e^{−c(log N/log log N)^{1/6}} (Raghavan v3) [PP]; 1/9 (Bloom–Sisask) arXiv-only | N·e^{−(2.2200+o(1))√log N} (EHPS; Duke "to appear" per author pages) [PP] | exponent 1 trivial; θ₃ ∈ [1/12 or 1/6, 1/2]; no formula | density increment vs archimedean convexity | C-021–C-023, C-126 |
| [N], k ≥ 4 | k=4 N/(log N)^c [PR]; k≥5 N·e^{−(log log N)^{c_k}} [PP]; claimed N·e^{−c_k(log N)^{ε_k}} for all k (OpenAI 159, paper-only) [AI] | N·e^{−c(log N)^{1/⌈log₂k⌉}} (Rankin/O'Bryant) [PR] | open | as above | C-025–C-027, C-048 |
| Z/NZ, 3-AP | within a factor 2 of [N] [DER] | same | ratio convergence open | as [N] | C-040 |
| F_3^n (cap sets) | 2.7551^n (Ellenberg–Gijswijt) [PR] | refereed 2.2202^n (FunSearch) [PR]; 2.2292^n (Lu) [PP]; 2.2296^n* (LaVerdi, AI-assisted, depends on Lu) [AI] | capacity exists (Fekete); value open; no fixed cap is optimal via products [PP] | polynomial method vs products and search | C-001–C-012 |
| F_p^n, p large | ((0.8414+o(1))p)^n [DER from EG] | (cp)^n, any c < √(7/24) = 0.540 [PP] | δ/n ∈ [0.1727, log 2) **[Finalize pass 2026-11-30 PT (QA-A-22): read δ/n ∈ [0.1726, 0.6161], or [0.1726, 0.6156] if 555tery's block lemma holds: the lower end is −ln J_∞ = 0.172647 (J_∞ = 0.8414343723) rounded down, the upper end is ln(1/√(7/24)) = 0.616072, or ln(1/√(73/250)) = 0.615501, rounded up]** | B vs A | C-029, C-030, C-042 |
| F_5^n, 4-AP | 5^n/n^c [PR]; N^{1−c} open (Green P9(iii)) | ≥ r₃(F_5^n) ≥ 3.271^n [PP] | slice rank provably useless (Karingula–Lovett) [PP] | increments only | C-034–C-037, C-031 |
| Z_4^n, 3-AP | 3.61^n (CLP 2017) [PR] | 3^{n−o(n)} (Elsholtz–Pach, via EHPS §1) [PR as cited] | open | B | C-038, C-039 |
| F_q[t], 3-AP | = F_q^n | = F_q^n | as F_q^n | B (the model *is* the problem) | C-056 |
| F_q[t], k-th-power differences | q^{(1−c(k,q))n} (Green, cite arXiv v4) [PR] | ≈ q^{n−n/2k} (Naslund, Q. J. Math. 2022) [PR] | exponent unknown | B | C-049–C-054 |
| [N]², corners | N²·e^{−c(log N)^{1/600}} (JLLOS Thm 1.1, FOCS 2025) [PR] | N²·2^{−(1.822+o(1))√log₂N}, infinitely many N (Green 2021) [PR] | open; denser than any known 3-AP set | increments vs convexity | C-062, C-063, C-067, C-068 |
| F_2^n × F_2^n, corners | N²·e^{−c(log N)^{1/178}}, N = 2^n [PR] | Ω(3.39^n/poly n) (CFTZ) [PR] | capacity in [3.39, 4]; tensor-rank methods cannot beat 4^{n−o(n)} [PR] | increments vs degenerations | C-064, C-069, C-070, C-072 |
| Finite groups, BMZ corners | \|G\|²·e^{−c(log \|G\|)^{1/1200}}; SL₂(F_p): 1/11 [PP] | — | — | increments | C-065 |
| [N], square differences | N·e^{−c√(log N log log N)} (Fan–Lott 2026) [PP]; claimed C·N^{1−c} (OpenAI 182) [AI] | N^{0.733412} refereed [PR]; claimed N^{0.7580758} (2026) | exponent existence open (Ruzsa) | vdC barrier; increments barred beyond (log)^{3/4} | C-081–C-092 |
| [N], cube differences | N^{59/60+ε} (FLMMR 2026) [PP] | — | — | power-saving vdC | C-088 |
| [N], shifted-prime differences | N^{1−10^{−18}} (Thorner–Zaman) [PR] | N^{C/log log N} = N^{o(1)} (Ruzsa) [PR] | exponent unknown | increments + sieve | C-093–C-097 |
| Distinct-degree polynomial progressions | N/(log N)^c (Shao–Wang 2025) [PR] | — | — | degree lowering | C-077 |
| [N]^d, similar simplices (d ≥ 4K+4) | N^{d−c} (Lott–Magyar–Ponagandla) [PP] | — | rotations restore power savings | non-homothetic | C-122 |
| [N], Sidon | N^{1/2} + 0.94304·N^{1/4} + O(1) [PP] | N^{1/2}(1−o(1)) (Singer) | leading term exact; second term open (#30) | counting + algebraic extremizers | C-101, C-102 |
| [N], B_h, h ≥ 3 | c₃ < 1.519, c₄ < 1.627 [PR] | (1−o(1))N^{1/h} | leading constant open | counting not tight | C-104 |
| [N], sum-free | ⌈N/2⌉ | ⌈N/2⌉ | exact | non-invariant equation | C-109 |
| Z/NZ, sum-free | per-N formula [PR] | same | no limit: limit points in [1/3, 1/2], values down to 2/7 | arithmetic of N | C-112, C-113 |
| 3-sunflower-free | 1.8898816^n [PR] | 1.5678684^n (2026 certificates) [AI] | capacity exists, value open | B vs A | C-019 |

### 2.2 Method barriers (consolidated; the 06 map lacked most of them)

- **Tri-colored barrier:** any method that also bounds tri-colored sum-free sets cannot beat 2.7551^n for cap sets [PR consequence] (C-014, C-015).
- **Corners:** the corner hypergraph has maximal induced-matching number, so slice, analytic, geometric and G-stable rank cannot beat 4^{n−o(n)} (CFTZ Cor. 37) [PR] (C-070).
- **k ≥ 4 progressions:** the k-AP tensor has maximal slice rank over every field (Karingula–Lovett, Sep 2026) [PP] (C-037).
- **Square differences, two barriers:**
  - Density increment on long progressions cannot beat X·e^{−c(log X)^{3/4}} (Green–Sawhney §9) [PP] (C-082).
  - The van der Corput method cannot give a power saving (Fan–Lott) [PP] (C-084).
- **Constructions:**
  - EG's finite-field bound caps building-block (EHPS-type) integer constructions below a threshold (Hunter 2401.16106 §5.1) [PP] (C-128).
  - Note 24 makes a fixed-block torus-slice version rigorous [DER, unrefereed] (C19).
- **Products:** no fixed cap set is optimal through products alone (Hametner–Tyrrell) [PP] (C-012).
- **3-APs:** no method-limit theorem is known (AC-G-112).

### 2.3 Cap sets and finite fields: key facts

- C₄ = lim r(F_3^n)^{1/n} exists [DOC/elementary] (C-001). As of 2026-11-30, Tao's page lists two lower bounds (C-003, C-004):
  - 2.2292 [L2026], unstarred;
  - 2.2296* [LaV2026], starred, meaning minimal verification, not refereeing (AC-X-027).
- The 2026 jump is about 3.05 times the whole 2004–2025 gain, not "four times" [NUM] (C-017).
- The deficiency window is δ/log|G| ∈ [0.0775, 0.2703], a factor of 3.49 [NUM] (C-016).
- Edel's 2.217389 is in Des. Codes Cryptogr. 31 (2004) 5–14. Tao's page still cites DCC 33 [DOC] (C-006).
- Holden caps (1104 points in F_3^9; 5744 in F_3^11) leave the record unchanged [PP] (C-011).
- Naslund's 2.2208 exists only as a citation in CLP [DOC] (C-007).
- Kelley–Meka transplanted to F_p^n gives only 2^{−κ_p n^{1/9}}·p^n [DOC] (C-008).
- Raghavan's F_q^n theorem has exponent 1/5, against 1/6 in Z [PP] (C-024).

### 2.4 Portals (corrected version of the 07 table)

| Portal | Direction | What crosses | Status | Claims |
|---|---|---|---|---|
| (6,3) / RS graphs / triangle removal | r₃ constructions → RS; removal → Roth (weak) | f(n,6,3) = Ω(n·r₃(n)); quasi-polynomial removal lower bounds | **Records come from corners:** Green 2021 (1/c² = 0.4345); Hunter 2025 (0.869; = 0.602 in log₂ normalization; abstract decimal misprinted). EHPS sets no record [PP] | C-136–C-140 |
| Brown–Erdős–Sós; #1178 | Behrend/Rankin → n^{2−o(1)} | Erdős asked whether ex₃(n,F_k) ≍ n·r_{k−3}(n); KSW: f₃(n,9,6) ≥ n²e^{−O((log n)^{2/3})} | portal for k ≥ 4; upper side locked by tower removal | C-144, C-145 |
| Property testing (graphs; Z_N; F_p^n) | Behrend → lower bounds | (1/ε)^{Ω(log 1/ε)}; F_p^n tight (ε/3)^{C_p} | F_p^n decoupled from integer r₃ [PR] | C-148–C-153 |
| NOF Exactly-N; NIH Equality | both ways | coloring number = N/r_k up to O(log N) (HPSSS Thm 20) | protocols → corners beat Behrend; reverse tunnel open for r₃ | C-156–C-168 |
| Matrix multiplication | r₃ ≥ M^{1−o(1)} → laser method | only M^{1−o(1)} | ω = 9/4 claimed exactly (24 Nov 2026), with no AP content in the README [AI]; best refereed 2.37134 | C-169–C-182 |
| van der Waerden | r_k ↔ W(k,r), w(3,k) | density and random translates | w(3,k) ≥ k^{Ω(log k)} (Cao) [PP]; ≤ e^{O((log k)^6 log log k)} from Raghavan v3 [DER] | C-183–C-192 |
| Primes | integer bounds → relative density | transference | 3-APs: (log log N)^{−1+o(1)} (Naslund); k=4: (log log N)^{−c₄}; k≥5: e^{−(log log log N)^{c_k}} [PP]; no Kelley–Meka transfer | C-193–C-198 |
| Ergodic theory | correspondence; Ruzsa → Khintchine counterexamples | qualitative | popular differences need tower-type N₀ [PR] | C-199–C-201 |
| DHJ / coding / LDC | Behrend → DHJ lower bounds; caps ⇔ distance-4 codes | shapes only | integer r₃ reaches coding only by analogy | C-203–C-208 |
| Fine-grained algorithms | KM technology → BMM, counting | technique, not values | combinatorial BMM now n³/2^{Ω(√log n)} (Cui–Liu–Woodruff) [PP]; 3SUM/APSP refutation claimed (Claude-credited) [PP] | C-210–C-217 |
| Quantum NOF | ? | cites or uses KM | exists (Wang–Wu–Yang); content unread | C-218 |

**What a better r₃ bound would change** [DER, unreviewed unless marked]:
- **Behrend shape r₃ ≤ N·e^{−c√ln N}:**
  - w(3,k) = k^{Θ(log k)}. The deduction is confirmed (C-190).
  - W(3,r) = e^{Θ((log r)²)} (C-130).
  - Testing 3-AP-freeness would need e^{Θ((log 1/ε)²)} queries (C-131).
  - NIH Equality would cost Θ(√log N) (C-133).
- **A literal (1+o(1)) formula** is invisible to every portal found (C-129, a heuristic). This holds only for the multiplicative reading of "asymptotic formula".

## 3. Corrections (note claim → canonical claim → evidence)

| Note claim | Canonical claim | Evidence |
|---|---|---|
| 06: corners in [N]² ≪ N²·e^{−Ω((log N)^{1/1200})} | exponent 1/600; 1/178 for F_2^n; 1/1200 only for non-abelian BMZ corners | V_analogues V39; C11; re-checked (C-063–C-065) |
| 06: CLP "mixes" Behrend and EHPS; V23 accepted 1.848 | CLP keeps them apart; its 1.848 is a log-base slip (EHPS = 2.2200 natural, 2.6665 base 2) | V23 refuted 06; V_connections V39; 90 C-05; re-checked (C-032, C-033) |
| 07: EHPS slightly improves removal-lemma lower bounds (1/c² 0.180 → 0.203) | refuted as a record claim: corner constructions hold the records | V_k3-lower V19; Hunter abstract re-checked (C-139, C-140) |
| 06: best square-difference bound is Green–Sawhney | Fan–Lott N·e^{−c√(log N log log N)}, plus the van der Corput barrier | V52; re-checked (C-083, C-084) |
| 06/V64: polynomial method "unknown/open" for 4-APs | slice rank is provably useless for k ≥ 4; other methods open | Karingula–Lovett; re-checked (C-037) |
| 06: polynomial method "unknown" for corners in F_2^n | tensor-rank barrier (CFTZ Cor. 37) | V64 (C-070) |
| 06: polylogarithmic bounds only for three-term distinct-degree patterns | N/(log N)^c for all distinct-degree progressions (Shao–Wang) | V47 (C-077) |
| 06 table: [N] 3-AP upper bound "Bloom–Sisask 1/9" | 1/12 refereed; Raghavan v3 1/6 preprint; 1/9 arXiv-only | C2, C3 (C-021–C-023) |
| 06: KM 1/11 vs 1/12 "arXiv v1 vs FOCS" | exposition v1/v2 say 1/11; ENT version and v3 say 1/12 | V16; C1; 90 C-01 (C-021) |
| 06: Edel 2.217389 in DCC 33 | DCC 31 (2004) 5–14 | V06 (C-006) |
| 06: 2026 jump "four times" the 2004–2025 gain | 3.05 times | V14 (C-017) |
| 06: Green–Tao 4-AP bound is Peluse Thm 1.6; "sources quoting it are wrong" | Thm 1.16; Ia re-proves the statement | V24, V25 (C-034, C-035) |
| 06: JLO TR24-170 [PROVEN] | withdrawn; subsumed by TR25-047 | V40 (C-066) |
| 06: Naslund extracted OpenAI's constant | per Naslund, Claude Opus 5.5 extracted it | V53 (C-085) |
| 06: Tao 1a "1.5098 → 1.50266" | baseline 1.50992; best unstarred 1.5027434868 | V67 (C-103) |
| 06: sum-free density of Z/NZ "oscillates between 1/3 and 1/2" | limit points in [1/3, 1/2]; values down to 2/7 | V73 (C-113) |
| 06: OpenAI's "9/4 known" is an extraordinary error? | self-citation to its own family 107 | V76 (C-124) |
| 07: ω ≤ 9/4 is the newest development | ω = 9/4 exactly claimed (24 Nov 2026); lower bound checked by its authors only | V13 (C-176) |
| 07 Contradiction 4: the ω record chain is inconsistent | chronological once dated | V14 (C-177) |
| 07 §6: Teräväinen–Wang k ≥ 4 bound from LSS | (log log N)^{−c₄} for k = 4 via Green–Tao | V31 (C-194) |
| 07 §2: BKLM applications in the DHJ paper | in the companion arXiv:2411.15133 | V37 (C-154) |
| 07 §9: "[AV26]" unverified | arXiv:2610.06783 (3SUM/APSP refuted; Claude-credited; Lean) | V44 (C-217) |
| 07 §5: w(3,k) ≤ e^{O((log k)^6 (log log k)^6)} | e^{O((log k)^6 log log k)} from Raghavan v3 Thm 1.4 | note 21; re-derived (C-189) |
| 07 §3: best 2-D corner bound is Shkredov | JLLOS 2025 | V38, V39 (C-161) |

## 4. Falsifiers for the headline claims

1. **Cap-set capacity C₄ ∈ [2.2292, 2.7551]** (lower end unrefereed).
   - Refuted if: an independent replay of Lu's ancillary certificates finds a line or a failed spectral inequality. The lower end then falls back to 2.2203 or 2.2202.
   - How to look: re-implement the checks from the paper's text in a non-Claude lane (SP-12).
2. **Corners in [N]²: e^{−c(log N)^{1/600}} upper and 2^{−1.822√log₂N} lower (infinitely many N).**
   - Refuted if: JLLOS's published Thm 1.1 states another exponent (as of v2 it states 1/600), or Green's construction contains a corner.
   - How to look: read the FOCS version; brute-force Green's sets at small parameters.
3. **Corner-free sets are denser than 3-AP-free sets, so triangle-removal records come from corners.**
   - Refuted if: a 3-AP-free construction appears with base-2 constant below 1.822. The 2026 claims sit near 2.66.
   - How to look: watch construction records (k3-lower cluster).
4. **Slice rank gives no exponential savings for k ≥ 4.**
   - Refuted if: the 4-AP tensor in F_5^n has slice rank exponentially below 5^n, or an error is found in Karingula–Lovett's maximal-slice-rank lemma.
   - How to look: referee the proof, and compute slice-rank lower bounds for small n.
5. **Square differences: N·e^{−c√(log N log log N)}, and the van der Corput method cannot reach a power saving.**
   - Refuted if: an admissible van der Corput polynomial has a₀ ≤ N^{−c}.
   - How to look: check Fan–Lott's lower-bound argument; run an LP for small N.
6. **Portals see r₃ only up to exponent shape (resolution limit)** [HYP].
   - Refuted if: some portal quantity is fixed by r₃ to within a factor 1+o(1).
   - How to look: pin the constants in CFL and HPSSS Thm 20 (AC-G-074).
7. **A Behrend-shape upper bound ⇒ w(3,k) = k^{Θ(log k)}.**
   - Refuted if: Cao's k^{Ω(log k)} construction fails. The density step cannot fail.
   - How to look: re-derive Cao's construction.
8. **ω no longer depends on 3-AP-free sets.**
   - Refuted if: the 9/4 proofs turn out to need Salem–Spencer-type sets, or the 9/4 claim collapses and the laser method (which uses M^{1−o(1)}) is the record again.
   - How to look: full-text search of OpenAI family 107 and of Shpilka's exposition.

## 5. Weird, opposite and distorted angles (kept, with tags)

- **From 06:**
  - **Same size, opposite fate:** Z/3^nZ is Behrend-sized, while F_3^n has at most 2.7552^n [DER] (C-043).
  - **The model is the territory** in F_q[t] [DER] (C-056).
  - **Characteristic 2 makes nonsense:** 3-APs collapse [DER] (C-060).
  - **Tri-colored inversion:** the colored relaxation is solved, the uncolored problem is not [PR] (C-014).
  - **Methods are blind in each other's worlds** [HYP] (C-119).
  - **Honest versus dishonest finite-field models** [HYP] (C-061). This is now complicated by the van der Corput barrier and the cube power saving.
  - **Nonlinearity helps** [HYP] (C-100). Similar simplices back it up [PP] (C-122).
  - **Existence of the limit is itself unknown** for Ruzsa's exponent and for Ramsey [PR status] (C-091, C-114).
  - **The answer depends on N mod 3** for sum-free sets [PR] (C-112, C-113).
  - **The uncanny valley of certified-but-unreviewed constants**, with one Tao-table record that was not an upper bound [DOC] (C-102, C-103).
  - **Lower bounds are finite certificates; upper bounds and asymptotics are not** [HYP].
  - **The large-p twilight** [HYP] (C-044).
  - **Corners as the "missing link"** [HYP]. Since corrected: tensor methods are barred (C-070).
  - **[N] has "full capacity" 1**, so all of #142 lives in a correction term [DER] (C-041).
- **From 07:**
  - **The 2-D problem has denser extremal sets than the 1-D problem** [DER from confirmed constants] (C-219).
  - **The reverse tunnel (protocols → constructions)** [HYP] (C-167).
  - **The ω portal is evaporating** [HYP] (C-181). Now ω = 9/4 is claimed.
  - **The midpoint mirror** [HYP; numerology] (C-182).
  - **"Finer" theorems can be exponentially harder:** popular differences need tower-type bounds [PR] (C-200).
  - **Orthogonal limits:** W(k,2) is a "large-k #142" [DER] (C-192). Fox–Hunter Cor. 2.1 treats growing k [PP] (C-184).
  - **Uncanny pseudorandomness** of random Behrend graphs (C-150).
  - **The NOF hat game, and min-max dense models** [HYP] (C-196).
  - **AI in the tunnels** [DOC]: an internal OpenAI model for ω; Claude for 3SUM/APSP; "GPT 6 Astra" in Dahia's paper, which is not this project's Astra 6.2 (AC-G-110).
  - **Carries as the villain** [HYP] (C-209).
  - **Coloring versus density:** they differ by a log N factor [DER] (C-133).
  - **The primes lag in an inverted way** (C-193).
  - **The finite-field "decoy" became a workshop** for EHPS [HYP].
- **Added by this reconciliation:**
  - **Triangle-removal records travel through the 2-D problem, not the 1-D one** [PP] (C-140).
  - **Slice rank fails exactly from k = 4** [PP] (C-037).
  - **The van der Corput barrier mirrors the tri-colored barrier** [PP] (C-084).
  - **"Products never suffice"** for cap sets [PP] (C-012). Strjker's 4-D block may echo it in the integers [HYP].
  - **"Cap set constant" means two different numbers** (equivocation) (C-013, AC-X-046).

## 6. Conflicts summary (51 rows)

35 are resolved, 8 open, 3 source-dependent, 3 moving targets and 2 equivocations.

**Open (8):**
- AC-X-001: Naslund's 2.2208 is unlocated.
- AC-X-014: the KLM-versus-BGG normalization of the Exactly-N lower bound.
- AC-X-021: which ω = 2 route the cap-set results ruled out (Coppersmith–Winograd's or Cohn–Kleinberg–Szegedy–Umans').
- AC-X-030: Tyrrell's 2.218021 digits.
- AC-X-034: whether Green's shifted-prime constant is "ineffective" or only "not explicit".
- AC-X-041: whether Cui–Liu–Woodruff's BMM gain comes through Kelley–Meka.
- AC-X-044: OpenAI "family 379" is assigned to both the sunflower and the ω = 9/4 preprints.
- AC-X-045: whether Bloom–Sisask's "1/7 natural limit" refers to the integers or to F_q^n.

**Source-dependent:**
- The Kelley–Meka exponent, 1/11 versus 1/12 (C1).
- The status of #3 (C12, C13).
- Raghavan's log log power (C3).

**Moving targets:**
- The square-difference cap (0.267 versus 0.2419).
- The database lag on #721.
- The cap-set record.

**Resolved, and worth carrying forward:**
- The CLP typo (AC-X-004).
- The JLLOS exponents (AC-X-023).
- EHPS and triangle removal (AC-X-024).
- Slice rank for k ≥ 4 (AC-X-025).
- The /142 edit date: 27 Nov 2026; the "4 Apr" reading came from a stale cache (AC-X-022, C8).
- The ω chain (AC-X-016).
- The Teräväinen–Wang k = 4 bound (AC-X-017).
- The form of the w(3,k) upper bound (AC-X-042).

## 7. Gaps: counts and the ten most important

**By class (118 rows):**

| Class | Rows |
|---|---|
| gap | 78 |
| issue | 10 |
| problem | 7 |
| blindspot | 7 |
| concern | 6 |
| hole | 4 |
| error | 4 |
| dilemma | 2 |
| bug | 0 |
| conflict | 0 (conflicts are in `AC_conflicts.csv`) |

**By status:** 85 open, 26 fixed (closed with the fix and its date), 7 accepted.

**The ten most important:**
1. AC-G-001 [hole]: the Lu and LaVerdi certificates have not been replayed (SP-12).
2. AC-G-062 [concern]: one model family wrote, checked and reconciled this cluster, and several confirmed results are themselves Claude-credited.
3. AC-G-112 [problem]: there is no method-limit theorem for 3-APs (SP-38).
4. AC-G-014 [hole]: unrefereed results (Raghavan, OpenAI 159) are used as the frontier (SP-14, SP-49).
5. AC-G-091 [gap]: Behrend-type constructions have no general optimality theorem, only class-restricted barriers (SP-19, SP-20).
6. AC-G-058 [issue]: the 18 corrections and 2 refutations were never merged into notes 06 and 07.
7. AC-G-042 [gap]: the (p, n) twilight regime is unmapped (SP-37, SP-08).
8. AC-G-021 [problem]: is the corner capacity of F_2^n × F_2^n below 4?
9. AC-G-094 [gap]: the 3SUM-hardness portal and 3-AP detection need revisiting after the AV26 claim.
10. AC-G-117 [dilemma]: should the report headline the newest claimed records or the refereed ones? The companion dilemma AC-G-116 concerns replaying untrusted code.

## 8. Cross-links to other clusters

- **k = 3 upper bounds** (Kelley–Meka, Bloom–Sisask, Raghavan, Kıral; SP-14, 38, 47): C-021–C-024.
- **k = 3 lower bounds and constructions** (EHPS, Hunter, 555tery, Strjker, walls, crossovers; notes 03, 24): C-125–C-128, C-139, C-140, C-202.
- **k ≥ 4 and the ratio question** (Rankin, LSS, OpenAI 159, the thresholds in C17, #1178, the communication twin; notes 04, 23; SP-36, 44):
  - C-026, C-027, C-048, C-145, C-168.
  - Note 23's refereed-only answer j ≤ 2048 should be j ≤ 4096. That correction belongs to the ratio cluster.
- **Formal and AI work** (#3 status, family 159 Lean; notes 10, 14): C-027, C-028.
- **Meaning and logic** (which reading of "asymptotic formula"; 08a): C-129, AC-G-096.
- **Asymptotic existence** (note 22, C18): C-041, C-115.
- **Sources and history** (erdosproblems pages, which need human fetches): C-028, C-145, C-191; AC-G-083.
- **Frontier scan** (note 21): C-011, C-012, C-037, C-108, C-212, C-218.

## 9. What nobody checked

- **Certificate and constant claims:** the mathematics behind Lu, LaVerdi, X-evolve, Holden, the sunflower R2026e certificate, the Sidon and C_4b certificates, Tao 1a's starred entries and the Ramsey 3.792 certificate.
- **OpenAI:**
  - families 107, 159, 182 and 379;
  - the 24 Nov ω lower bound;
  - the Lean of Zuiddam and of Doğan–Lysikov–Sakabe–Walter.
- **AV26:** the algorithms and their Lean certificates.
- **07 citations no ledger opened:** CFL constants, BGG, Alon 2002, AMS, Fox–Huang–Sudakov, Assadi, Fox–Zhao, GKK, ABKL, Bhattacharyya–Xie, BHK, Polymath, Bierbrauer–Edel and Briët–Dvir–Gopi.
- **Derivations:** 07's consequences (b)–(f), and 06's mechanism derivations other than supermultiplicativity.
- **Content read only at abstract level or not at all:** Shao's "Gowers-uniform sets with few APs", Wang–Wu–Yang's quantum NOF paper, and Cui–Liu–Woodruff's mechanism.
- **Live erdosproblems pages** (/721's edit date in particular).
- **Citation-only inputs:** the Elsholtz–Pach original and the p-range of Elsholtz–Klahn–Lipnik.
- **Independence:** no non-Claude lane has re-checked anything in this cluster.
