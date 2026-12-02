# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Patches to the base map rows (D2AS_rows_map.py) plus the extra map rows, gap rows, conflict rows,
# null-search rows and improvement rows for the Astra delta (BASE d987d4dc2e .. CUT ee93511a59).
# Plain ASCII. Consumed by D2AS_build.py.
from D2AS_rows_map import MAP, A, L, V, C

R = "reconciled/tools/"
T_LP = R + "D2AS_full_lift_lp.py"
T_MILP = R + "D2AS_milp_groups.py"
T_COMP = R + "D2AS_complement.cpp"
T_ORB = R + "D2AS_cyc_orbits.py"
T_SEAM = R + "D2AS_seams.py"
T_SP = R + "D2AS_strict_prefix27.py"
T_LINK = R + "D2AS_linkcheck.py"
RUN = " (run 2026-12-01 PT by claude-sonnet-5-5)"


def find(substr):
    for i, r in enumerate(MAP):
        if substr in r[1] + "|" + r[2]:
            return i
    raise KeyError(substr)


def patch(substr, verdict=None, evidence=None, cls=None, decision=None, ref=None, append=None):
    i = find(substr)
    r = list(MAP[i])
    if verdict is not None: r[4] = verdict
    if ref is not None: r[5] = ref
    if evidence is not None: r[6] = evidence
    if append is not None: r[6] = r[6] + " " + append
    if cls is not None: r[7] = cls
    if decision is not None: r[8] = decision
    MAP[i] = tuple(r)


# ------------------------------------------------------------------ patches to base rows
patch("The strict-positive-prefix language at cutoff 27 has 79,685", verdict="agree",
      evidence="Own recount " + T_SP + RUN + ": 79,685 words including the empty word, maximum weight 30, last nonempty level 62, levels 54..63 = 344,345,9,9,9,10,1,1,1,0, and all 64 level counts equal the list in strict_prefix.json. Different code from theirs (plain strings, one weight function).",
      decision="adopted")
patch("exactly two maximizing periodic orbits up to translation, both of least period 28", verdict="agree",
      evidence=C + " (cutoff27_two_orbits_affine): both words are legal through step 27 and x -> 23x mod 28 maps one support onto the other. Own exhaustive count " + T_ORB + RUN + ": Z/28 has exactly 56 eight-point sets free of every cyclic triple = 2 rotation classes; Z/35, Z/42 and Z/49 have none at the density-2/7 size (10, 12, 14 points). Periods beyond 49 and the closure-graph argument were not replayed.",
      decision="adopted; open: periods above 49 rest on their orbit-closure graph")
patch("full one-round Sherali-Adams lift of the 3-AP independent-set LP on [0,N) has optimum F(N) = 4N/7", verdict="agree",
      evidence="Own LP " + T_LP + RUN + " (scipy HiGHS, model written from the note, floating point, tolerance 1e-7): F(N) for N = 0..24 equals 0,1,2,2,3,4,4,4,60/13,36/7,166/29 and then 4N/7 at every N from 11 to 24. The exact rational dual certificates (certificates.json) were not replayed.",
      decision="adopted; open: exact-rational check of the 15 block certificates")
patch("F(0..10) = 0, 1, 2, 2, 3, 4, 4, 4, 60/13", verdict="agree",
      evidence=T_LP + RUN + ": LP optimum equals 60/13, 36/7 and 166/29 at N = 8, 9, 10 (floating point). " + C + " also checks the printed 10-site point exactly (555 non-box rows).")
patch("Neon's claim C19", append="Own LP " + T_LP + ": F(7) = 4 and the full-lift value at N = 4, 5 is 3, 4.")
patch("Prior art named by the team: Dash (2001", verdict="partly",
      evidence="Burer-Vandenbussche text (tavily extract of the authors' PDF, 2026-12-01 PT) read: Table 2 gives the CPLEX bound over N(K) as 34.2857 at n = 60 and 40.0000 at n = 70 (= 240/7 and 40), so the team's citation is correct. The third column of that table (augmented Lagrangian) shows 34.6688 and 40.7446; an LLM page-extractor returned that column as the answer, a reminder to read tables directly. Dash's thesis was not read.",
      decision="adopted; open: read Dash Ch. 6")
patch("(Z/4)^3 has four-distinct-term maximum 36", verdict="agree",
      evidence=C + " (Z4cubed_four_term_witness): 448 supports, 36-site witness free. Own MILP " + T_MILP + RUN + ": scipy/HiGHS optimum 36 with gap 0 in 1 s (solver result, no proof certificate).")
patch("the largest subset of the 64-element Heisenberg group H_4", verdict="agree",
      evidence=C + " (H4_four_term_witness): 3,584 ordered progressions, 832 supports, 32-site witness free. Own MILP " + T_MILP + RUN + ": optimum 32, dual bound 32, gap 0, 28 s (solver result, no proof certificate). Their 1.02e9-node exhaustion was not replayed.",
      decision="adopted; open: machine-checkable certificate (LRAT or Lean) for 33 infeasible")
patch("(Z/8)^2 has four-distinct-term maximum 28", verdict="agree",
      evidence=C + " (Z8squared_four_term_witness): 1,632 supports and a free 28-site witness. Own MILP " + T_MILP + RUN + ": optimum 28, gap 0, 93 s (solver result, no proof certificate).",
      decision="adopted; open: certificate for 29 infeasible")
patch("in H_4 the largest set with no five distinct right-progression terms has size 48", verdict="agree",
      append="Own MILP " + T_MILP + RUN + ": H_4 five-term optimum 48 (gap 0, 0.3 s).")
patch("number of 3-APs in the complement of a maximum 3-AP-free subset", verdict="agree",
      evidence="Own exhaustive recount " + T_COMP + RUN + ": all 40 rows of census.tsv (N = 1..40: r_3, number of maximizers, minimum and maximum complement triples) reproduced exactly, including N = 7 (10 maximizers, 0..1), N = 39 (14, 307, 102..118) and N = 40 (15, 20, 110..113). Search finishes in 0.1 s.",
      decision="adopted")
patch("In [7] there are ten maximum 3-AP-free sets", append="Re-confirmed by " + T_COMP + " (10 maximizers at N = 7).")
patch("the two maximizing orbits have no legal abrupt junction", verdict="agree",
      evidence="Own recount " + T_SEAM + RUN + " from the two canonical words: family rows (A,A) 784 pairs, 40 legal, crossing 0..52, sum 12,544; (A,B) and (B,A) 0 legal, 3..32; (B,B) 28 legal, 0..33. Same-family legal joins are 68, but 56 of them are the identity continuation (left phase equals right phase); only 12 are genuine seams, all in the A-to-A family. Deletion-cost histogram not recomputed.",
      decision="adopted")
patch("saturation theorem earlier described as original", verdict="partly",
      evidence="arXiv abstract page fetched 2026-12-01 PT: arXiv:2401.06283 exists (Csajbok and Nagy, 'Complete 3-term arithmetic progression free sets of small size in vector spaces and other abelian groups', v4 27 Sep 2025); its abstract treats vector spaces and cyclic groups. It does not mention intervals {1..N}, the setting of the atlas saturation claim, so the attribution of the interval theorem is not established by what we read. Our ledger cites a different identifier (2606.30186) for the cyclic-group statement.",
      cls="concern", decision="open: read the paper body for an interval statement")
patch("COMB-044 table: at modulus 5, k = 5", verdict="partly",
      evidence="arXiv abstract page fetched 2026-12-01 PT (Elsholtz, Fuhrer, Furedi, Kovacs, Pach, Simon, Velich, 'Maximal line-free sets in F_p^n', v2 7 May 2024): abstract states r_5(F_5^3) >= 70. The upper bound 73 (Theorem 1.5) is not in the abstract; not read.",
      decision="open: read Theorem 1.5")
patch("Packaging: Lean 4.35.0, zero Mathlib", verdict="partly",
      evidence="Delta read at the cut-off: lean/lakefile.toml has 13 default targets since commit dfd4df8 (adds Witness211 from lab/witness211, outside this reader's scope); the README table still lists four files; lean/Debug.lean is an unreferenced scratch file with #eval lines; lab/astra_heisenberg/OddCoordinates.lean needs Lean 4.33.1 with Mathlib, unlike the core-only 4.35.0 lane. 68 tracked build artefacts were removed in b12cd1b.",
      cls="issue")
i = find("No file changed between the two commits")
r = list(MAP[i]); r[2] = "No file under erdos142-codex-computation/ changed between BASE and CUT."; r[3] = "META|k=-|codex-computation-delta|git|no change d987d4d..ee93511"
r[6] = "git diff --name-status d987d4dc2e..ee93511a59 -- erdos142-codex-computation is empty (re-run 2026-12-01 PT)."; MAP[i] = tuple(r)
i = find("no fixed inverse power of D")
r = list(MAP[i]); r[5] = "E142-C-0707"; MAP[i] = tuple(r)

patch("Priority of the cutoff values beyond the published Raff-Zeilberger table", evidence="One Tavily advanced search (2026-12-01 PT) for exact beta_3(D) tables found nothing beyond the Raff-Zeilberger range (D2AS-N-001); no novelty claim is made by the team, none is made by us.")

patch("max over p >= 13 of c(p)/p = 6/19", append="Own exhaustive cap computation reconciled/tools/D2AS_roth_escape.py (run 2026-12-01 PT): c(p) for p = 13..27 gives maximum ratio 6/19 attained only at p = 19; the all-period tail follows from the note's inequality c(p)/p <= beta_3(13) = 6/19.")

# ------------------------------------------------------------------ extra rows
EXTRA = [
 (A, "seats/astra-ledger-repair.md (bound registry corrections) B044", "BOUND B044: 8/27 is the maximum among words with period at most 68 at cutoff 19; the checkpoint holds a completed decision for every period 1..68 (threshold floor(8p/27)+1 excluded each time); a local replay confirms the maxima through period 40.",
  "COMPUTE|k=3|period-search(D=19)|Astra2026-B044|max 8/27 for periods <= 68", "partly", "E142-G-0742; E142-G-0742 (our C2 checkpoint)",
  "The note still cites our own checkpoint erdos142-opus-computation/cross_model_audit/results_period_check_D19.json, so the check is not independent of our lane; the 8/27 value itself is exact by Neon's certificate. Not re-run by us.", "concern", "adopted"),
 (A, "seats/astra-ledger-repair.md (table)", "26 findings changed class (e.g. B29 derived to gap, M04 nonsense to error) and four evidence labels changed from computed to computer-assisted; zero other cells changed; 179 rows then passed schema checks.",
  "META|k=-|ledger-reclassification|Astra2026-ledger-repair|26 class changes; 4 label changes", "unverifiable", "none (new)", "Row set belongs to the GLM registers (FINDINGS.tsv, outside this reader's scope); not recomputed.", "", "adopted"),
 (A, "seats/astra-research-synthesis.md", "Grok's later C implementation reproduced the four-term ladder through 21 and checked five- and six-term entries; a round-seven reader quarantined eight admitted steps across a selected Mathlib build.",
  "COMPUTE|k=4-6|grok-round7|Grok2026|four-term ladder to 21 reproduced; 8 steps quarantined", "unverifiable", "none (new)", "Grok artifacts (grok-dossier/) are outside this reader's scope.", "", "open: left to the Grok reader"),
 (A, "seats/astra-research-synthesis.md; lab/tsotchke_fit/seed_control.json", "The annealing prototype matched the known optimum at 19 of 21 interval lengths, missing 36 and 37; fresh seeds returned 13,14,14,14 at 36 and 14 four times at 37; a separate increasing-set search proves both optima are 14.",
  "COMPUTE|k=3|annealer-seed-control|Astra2026-tsotchke-fit|optima at N=36 and 37 are 14", "agree", "none (new)", "Own exhaustive search " + T_COMP + RUN + ": r_3(36) = 14 (2 maximizers) and r_3(37) = 14 (4 maximizers). The annealer runs themselves were not repeated.", "", "adopted"),
 (A, "seats/astra-research-synthesis.md", "The Neon Lean core has 40 audited theorem declarations; the patched formal statement still admits its answer.",
  "FORMAL|k=*|neon-lean-core|Astra2026-synthesis|40 declarations; patched statement admits its answer", "unverifiable", "E142-G-0056; E142-G-0085", "Neon's Lean is outside this reader's scope. The second clause is consistent with the Kalmar-elementary objection E142-C-0644.", "", "adopted"),
 (A, "seats/astra-research-synthesis.md", "Grok's expanded inventory adds three third-party repositories; the broader list has 30 entries; 27 local mirrors, three of them forks; one mirror 70 commits behind.",
  "META|k=-|tsotchke-inventory|Astra2026-Grok2026|27 mirrors plus 3 third-party", "unverifiable", "none (new)", "Not re-fetched.", "", "adopted"),
 (A, "lab/astra_heisenberg/CosetRelaxation.lean; coset_relaxation.md", "At modulus five every nonidentity direction generates a five-cycle, so caps of 3 (k = 4) and 4 (k = 5) characterize progression-freeness on every affine line of F_5^3 (Lean theorem affine_four_and_five).",
  "FORMAL|k=4-5|affine-five-cycle-cap|Astra2026-CosetRelaxation|cap 3 for k=4, cap 4 for k=5 on lines of F_5^3", "agree", "none (new)", "Elementary: any four points of a 5-cycle are the four terms following the missing point. Lean not compiled by us.", "", "adopted"),
 (A, "lab/astra_prefix_density/README.md (table)", "Table column 'upper-graph histories at first cutoff' lists 285,000 (D = 28), 549,103 (29-36), 2,978,184 (37-38) and 4,350,322 (39, first upper 1/4).",
  "COMPUTE|k=3|prefix-graph-sizes|Astra2026-APFX1|285000;549103;2978184;4350322 histories", "disagree", "none (new)",
  "The receipt in lab/astra_prefix_crosscheck/receipt.tsv and our own verifier " + V + " give 45,380 (D = 28), 84,914 (29), 426,213 (37) and 600,826 (39 at 1/4) stored histories for the jump-history graph. The README column evidently counts a different, unnamed Python state space; the column header does not say so.", "issue", "not adopted: ambiguous column; the receipt numbers are the ones reproduced"),
 (A, "seats/astra-audit-white-paper/white-paper.md (and .pdf)", "Link to 'Grok paper' ../../grok-dossier/WHITE_PAPER.pdf.",
  "META|k=-|white-paper-links|Astra2026-white-paper|broken link to grok-dossier/WHITE_PAPER.pdf", "error-in-model", "none (new)", T_LINK + RUN + ": 374 relative links in the delta files, one target absent from the cut-off tree (grok-dossier/WHITE_PAPER.pdf; only WHITE_PAPER.md and edition PDFs exist).", "bug", "adopted"),
 (A, "seats/astra-audit-white-paper/white-paper.md section 6; lab/astra_donor_replay/README.md", "Section 6 prints the repository owner's full legal name and handle; the donor replay README prints a Windows profile path and local tool paths (C:/Users/..., Z:/Tools/...).",
  "META|k=-|privacy-white-paper|Astra2026|owner name and local paths in public files", "partly", "E142-G-0678; E142-G-0679; E142-G-0680", "Read at the cut-off (grep for the owner's name, ORCID-like strings and absolute paths in the delta files). We do not repeat the identifiers here.", "concern", "adopted"),
 (L, "lean/Debug.lean", "A scratch file with #eval lines (r 4 6, r 4 7, apFreeMask counts) is tracked in the Lean project.",
  "META|k=4|lean-debug-file|SharedRepo2026|stray Debug.lean", "agree", "none (new)", "File read; not imported by the lakefile targets.", "issue", "adopted"),
 (L, "lean/VerifyAxioms.lean; lean/VerifyFiniteAxioms.lean (diff)", "Axiom printouts extended to the new lemmas (r_one, r_le_succ, r_pos, relOne_zero_iff, candidate_eventually_pos) and to ten finite facts; comments say 'no axioms beyond the kernel' while lean/README.md says the decide proofs depend on propext.",
  "FORMAL|k=*|axiom-printouts|SharedRepo2026|VerifyAxioms and VerifyFiniteAxioms", "partly", "none (new)", "Source read; the two statements about axiom use disagree and were not settled by compiling (Lean audit belongs to the separate scout).", "issue", "open: compile and read the #print axioms output"),
]
MAP.extend(EXTRA)

# ------------------------------------------------------------------ gaps
GAP_HDR = ["local_id", "class", "title", "detail", "origin", "status", "next_step", "linked_subproblem", "glm_finding_ids", "cluster"]
GAPS = [
 # team's own gaps, errata and limits (origin keeps their identifiers)
 ("gap", "Exact beta_3(52) and the shape of the plateau after cutoff 51 are open", "Bracket 14/65 <= beta_3(D) <= 11/48 (width 43/3120) for 52 <= D <= 64. A trial for 8/35 hit its 4,500,000-history budget.", "APFX3; seats/astra-research-synthesis.md", "open", "Find a period above 65 beating 14/65 or push the upper certificate below 11/48 (our verifier needs about 20 s at D = 52).", "bounded differences k=3", "", "cutoff-ladder"),
 ("gap", "Equality cases of the new plateaus (28-38 and 39-51) are not classified", "Only the cutoff-19 plateau has a classification of maximizing words (81 orbits); for 27 two orbits; none for 28..51.", "APFX1; APFX2; research-synthesis", "open", "Enumerate zero-slack cycles of the jump-history graphs with own code.", "bounded differences k=3", "", "cutoff-ladder"),
 ("gap", "Priority of cutoff values 28..51 is stated as unverified", "Neither a novelty nor a prior-art claim is made; our one-search null (D2AS-N-001) found no earlier source beyond Raff-Zeilberger tables through D = 17.", "APFX1; APFX2; cyclic27 README", "open", "Ask the authors of arXiv:0907.2831 or search theses and OEIS again later.", "priority", "", "priority"),
 ("problem", "Maximizing words at cutoff 27 are classified only as periodic orbits and invariant measures", "Individual maximizing-density sequences may carry density-zero defects; no stability inequality like the cutoff-19 one is derived for 27.", "cyclic27 README (Derived consequence)", "open", "Derive the analogue of the 1516q+1515 inequality from the 27 strict-prefix graph.", "bounded differences k=3", "", "cutoff-ladder"),
 ("gap", "Exact density of the intermediate step sets [19]+{27} and [19]+{21,27} is open", "Only upper bounds 16/55, 25/86 and 384/1321 and lower bound 2/7; these step sets are not cutoffs.", "ASBP; multilag README; white paper s3", "open", "Low value now that the full cutoff 27 is exact; keep as method record.", "bounded differences k=3", "ASPB3", "relaxations"),
 ("problem", "Limiting density of the order-two Boolean moment relaxation is unknown", "Certified limit <= 46363623121702599/115000000000000000 (< 0.403162); no matching lower bound.", "ALS2A; ALS2B", "open", "Higher-order certificates or a primal feasible moment array.", "relaxations of r_3", "", "relaxations"),
 ("gap", "Exact G(N) for the PSD first lift is known only up to N = 14; G(15) lies in [25/3, 433/51]", "Order of G(N) - N/2 open (liminf >= 1 claimed).", "astra_psd_onset; astra_psd_cut; psd-windows", "open", "Exact SDP for N = 15, 16 with rational rounding.", "relaxations of r_3", "", "relaxations"),
 ("hole", "Upper bounds 32 (H_4), 28 ((Z/8)^2) and 36 ((Z/4)^3) have no machine-checkable certificate", "Their C++ exhaustion (1.02e9 nodes) is one program; our MILP (HiGHS) agrees (32, 28, 36, gap 0) but is a solver result, not a proof object.", "astra_heisenberg README; z8_square.md", "open", "Emit DRAT/LRAT for the 33-set (H_4), 29-set ((Z/8)^2) and check with drat-trim, or prove in Lean.", "finite groups", "", "finite-groups"),
 ("gap", "Four-term optimum on the 125 sites of H_5 / AG(3,5) lies in [42,44]", "A 43- or 44-site set must extend one of two affine-equivalence classes of 11-point plane sections (9,000 sections: 6,000 + 3,000).", "five.md; Edel-Landjev Thm 8", "open", "Exhaust extensions of the two classes (own code).", "finite groups", "", "finite-groups"),
 ("gap", "Five-term optimum in AG(3,5) lies in [70,73]", "Lower bound 70 is in the Elsholtz et al. abstract; 73 is their Theorem 1.5 (not read).", "coset_relaxation.md", "open", "Read Theorem 1.5; SAT-check 74.", "finite groups", "", "finite-groups"),
 ("gap", "No theorem forces infinitely many log-concavity failures of the independent-set counts", "Known failures: 58, 59, 63, 64, 65 (OEIS triangle) and 74 (Grok counter, unverified here).", "entropy_tail README; research-synthesis", "open", "Extend the triangle past 70 with own counter.", "entropy route", "", "counting"),
 ("gap", "Q(D) = beta(2D)/beta(D) tends to 1 (slow variation of beta_k) is open", "Equivalent to slow variation at every dilation; loss frequency bounded by O(sqrt H) for triples but sparse large losses are not excluded.", "ADBL2; ADBL3", "open", "Compute beta_3(52..64) exactly to extend the exact ratios beyond D = 25.", "scale comparison", "", "scale-comparison"),
 ("problem", "Four-term saturation minimum beyond N = 20 and its growth are open", "Census 1..20 recomputed by us; minimum 7 for N = 12..16 and 8 for N = 17..20.", "AS20", "open", "Run the census to N = 30 with a smarter search.", "saturation", "AS20", "saturation"),
 ("gap", "The 312 DRAT proofs behind Grok's exact values are in a private archive", "Only SHA-256 digests (trace-replay.tsv) are public; a third party cannot replay the 66,721,254 proof lines from the repository.", "CC5; CC3; astra_audit README", "open", "Publish the proofs compressed or a deterministic regeneration script with pinned solver.", "exact values", "", "audit"),
 ("blindspot", "Priority of several finite formulas is stated as unverified", "F(N) = 4N/7 for all N >= 11, the PSD window bound, one-deletion counts, disjoint packing, the {1,3} extremum and the growing-k schedule.", "astra-full-sa; psd-windows; short-intervals; disjoint-packing; pair-formulas; diagonal-limits", "open", "Literature pass on lift-and-project for AP instances (Dash, Burer-Vandenbussche, Gasarch-Glenn-Kruskal) and on mixed van der Waerden numbers.", "priority", "", "priority"),
 ("concern", "The corpus capture and catalogue are private", "3,707 file entries and the SHA-256 snapshots cannot be inspected by a third party; the public project carries only aggregate counts.", "CC1; astra_audit README", "accepted", "Accepted by the team; publish a path-level digest list if reuse is intended.", "provenance", "", "audit"),
 ("issue", "CP-SAT searches at cutoff 27 returned UNKNOWN at thirteen periods and INFEASIBLE without replayable certificates", "Moot after the exact value 2/7, but the README still presents them as evidence for the lower endpoint.", "astra_step27_lower README", "open", "Add a note that the exact certificate supersedes the solver runs.", "bounded differences k=3", "", "cutoff-ladder"),
 # our findings about the delta
 ("issue", "White paper (md and pdf) is stale on the headline cutoff-27 result", "It certifies [2/7, 384/1321] and lists 'a verified period denser than 2/7' as an unresolved test; the same seat's cyclic27 README proves 7 f_27(n) <= 2n + 30 and beta_3([27]) = 2/7. We reproduced the exact value (jump-history verifier: status UPPER, largest label 30; strict-prefix recount 79,685 words).", "seats/astra-audit-white-paper/white-paper.md; white-paper.pdf", "open", "Regenerate the paper with the exact value and the ladder to 51; keep the old bound as dated history.", "bounded differences k=3", "ASPB3", "stale"),
 ("issue", "Several Astra files still call cutoff 27 open or give only intervals, with no forward pointer", "seats/astra-ledger-repair.md ('exact density at cutoff 27 remains open'), seats/astra-sparse-differences.md A7-A9, lab/astra_step27, astra_step27_lower, astra_multilag and astra_phase_breaks READMEs.", "those files", "open", "Add one line 'superseded by the exact value, see lab/astra_cyclic27'.", "bounded differences k=3", "ASBP2; ASPB3", "stale"),
 ("issue", "Four-term cutoff-22 bracket in the research synthesis is stale", "seats/astra-research-synthesis.md gives 11/27 <= beta_4(22) <= 7/16; the repository frontier text (AGENTS.md) and lean/CertificateGap.lean history give 16/39 with sharp constant 236. Not checked by us (files outside this reader's scope).", "seats/astra-research-synthesis.md", "open", "Update the paragraph; have the reader of lab/cutoff22-* verify 16/39.", "bounded differences k=4", "", "stale"),
 ("concern", "Personal and local data in public Astra files", "The white paper prints the repository owner's full name and handle; the donor replay README prints a Windows profile path and tool paths. Same class as E142-G-0678 and E142-G-0679.", "white-paper.md section 6; astra_donor_replay README", "open", "Replace with 'the repository owner' and with relative or placeholder paths.", "privacy", "", "privacy"),
 ("bug", "Broken link in the white paper", "../../grok-dossier/WHITE_PAPER.pdf does not exist at the cut-off (we checked 374 relative links; 1 broken).", "seats/astra-audit-white-paper/white-paper.md", "open", "Point to WHITE_PAPER_edition2.1.pdf or the .md.", "docs", "", "docs"),
 ("concern", "Astra files hard-wire the current path and the old model-branded name of our dossier", "Six links in seats/astra-claim-review.md, one in the white paper and one in lab/astra_audit/figures/README.md use research_notes/Erdos 142 Opus research dossier/..., and the paper calls it 'the separately reconciled Opus research dossier'. The owner wants the public name 'Erdos #142 Research Dossier'; renaming breaks the links.", "seats/astra-claim-review.md; white-paper.md; astra_audit/figures/README.md", "open", "Decide the rename first, then update all eight links in one commit.", "naming", "", "provenance"),
 ("concern", "Verification of the cutoff-19/27 certificates is correlated", "step27, phase_breaks, multilag and the stability note all run on the 14.3-million-state graph and potential of the Neon plateau replay (audit.cpp) and are written by one seat; the prefix cross-check (cutoff 39) is a second program by the same seat. Our independent jump-history verifier covers only the exact ladder 27..52, not the 16/55, 25/86, 384/1321, 517/1746 or 1559/5265 certificates.", "astra_step27; astra_phase_breaks; astra_multilag; astra_prefix_crosscheck", "open", "Write an own all-edge potential checker for the 38-bit graph (needs about 164 MiB) and replay the three potentials.", "verification", "ASBP2", "verification"),
 ("issue", "lean/README.md is out of date and internally inconsistent", "It lists four files while the lakefile has 13 default targets (15 libraries); it says decide proofs depend on propext while FiniteFrontier.lean and VerifyFiniteAxioms.lean say no axioms; lean/Debug.lean is an unreferenced scratch file.", "lean/README.md; lean/FiniteFrontier.lean; lean/Debug.lean", "open", "Regenerate the table from lakefile.toml; run #print axioms and quote the real output.", "formal", "", "formal"),
 ("concern", "Toolchains differ across the formal files and the README mentions only one", "Root lean/: Lean 4.35.0, no Mathlib. lab/astra_heisenberg/OddCoordinates.lean: Lean 4.33.1 with a pinned Mathlib commit. CosetRelaxation, FiveTerm and CosetCounterexample: 4.35.0 standard library.", "lean/README.md; lab/astra_heisenberg README", "open", "State the toolchain per file in lean/README.md.", "formal", "", "formal"),
 ("concern", "Conditional Lean theorems may be quoted as unconditional", "Cutoff23Plateau.exact_of_upper takes the affine upper bound at cutoff 23 as a hypothesis (Upper 23 166); CertificateGap's four-term bracket takes the certificate as a hypothesis; only lower words, sharpness witnesses and arithmetic are kernel-checked. The AGENTS.md frontier line states the densities without that caveat.", "lean/Cutoff23Plateau.lean; lean/CertificateGap.lean", "open", "Label these as 'conditional on an externally replayed certificate' wherever they are quoted.", "formal", "", "formal"),
 ("concern", "Attribution of the three-term saturation theorem to Csajbok and Nagy is not established for intervals", "arXiv:2401.06283 (v4, 27 Sep 2025) studies complete 3-AP-free sets in vector spaces and cyclic groups. Whether it, or a later paper, covers the interval {1..N} claim s_3(N) <= 2 sqrt(N) was not checked.", "seats/astra-research-synthesis.md", "open", "Read the paper body for an interval statement.", "priority", "", "priority"),
 ("issue", "Ambiguous column in the cutoff-28..39 table", "lab/astra_prefix_density/README.md lists 285,000 / 549,103 / 2,978,184 / 4,350,322 'upper-graph histories'; the receipt and our verifier give 45,380 / 84,914 / 426,213 / 600,826 for the jump-history graph. The older table is also kept beside the 'Latest result' banner (3/13 exact) without a strike-through.", "lab/astra_prefix_density/README.md", "open", "Name the state space of each column or drop the old table.", "docs", "", "docs"),
 ("issue", "'Exactly 68 same-family joins are legal' hides that 56 are the identity continuation", "Counting phase pairs with equal left and right phase as junctions; only 12 genuine seams (all A to A) are legal. Our recount reproduces every table cell.", "seats/astra-research-synthesis.md; astra_donor_replay README", "open", "Say '12 genuine seams plus 56 trivial continuations'.", "docs", "", "docs"),
 ("concern", "Model identity of the 'Astra 6.2' seat is a label only", "Seat files and READMEs give no model ID or run log; the model name comes from the repository owner's declaration and from AGENTS.md. Same issue as E142-G-0306 and E142-G-0363.", "seats/astra*.md; lab/astra_*", "open", "Record the exact model ID and date in each file header.", "provenance", "", "provenance"),
 ("gap", "Our verification of the Astra relaxation and group results is partial", "Rational Gram certificates (Lasserre order 2), PSD onset duals, the 15 SA block certificates, center.json and the Lean files were not replayed; the LP/MILP checks reproduce values but not certificates.", "D2AS_map.csv rows marked open", "open", "Write exact-rational replays for certificates.json and dual_bounds.json (standard library, fractions).", "verification", "", "verification"),
]

# ------------------------------------------------------------------ conflicts
CONF_HDR = ["local_id", "topic", "side_a", "side_b", "resolution", "status", "evidence", "cluster"]
CONFLICTS = [
 ("Exact density beta_3 at cutoff 27", "Astra white paper, sparse-differences A7-A9, ledger-repair, step27/multilag READMEs and our E142-X-536: interval [2/7, 517/1746] or [2/7, 25/86] or [2/7, 384/1321], exact value open.",
  "Astra lab/astra_cyclic27 (later): beta_3([27]) = 2/7 with 7 f_27(n) <= 2n + 30.", "Resolved in favour of the exact value 2/7: our independent jump-history verifier returns UPPER with largest label 30 for (p,q) = (2,7) at D = 27, a strict-prefix recount gives 79,685 words and maximum weight 30, and the period-28 word is free through step 27 (all 756 start/step pairs).", "resolved",
  "reconciled/tools/D2AS_prefix_verifier.cpp; D2AS_strict_prefix27.py; D2AS_checks.py (lower_word_D27_p28)", "cutoff-ladder"),
 ("Cutoff-22 four-term density", "seats/astra-research-synthesis.md: 11/27 <= beta_4(22) <= 7/16.", "AGENTS.md frontier and lean/CertificateGap history: beta_4(22) = 16/39, 39 f(n) <= 16n + 236 sharp.", "Not checked here (the evidence sits in lab/cutoff22-*, outside this reader's scope). The two statements are compatible as numbers; the synthesis is the stale one by date.", "moving-target", "none by us", "cutoff-ladder"),
 ("Meaning of 'same-family joins legal' in the seam experiment", "Synthesis: exactly 68 same-family joins are legal.", "Recount: 56 of the 68 are left-phase = right-phase (no seam); 12 are genuine A-to-A seams.", "Both statements are numerically correct; the word 'join' covers both.", "equivocation", "reconciled/tools/D2AS_seams.py", "docs"),
 ("Axiom use in the finite Lean facts", "lean/FiniteFrontier.lean header and VerifyFiniteAxioms.lean comment: no axioms beyond the kernel.", "lean/README.md: decide proofs depend on propext; the two count theorems on no axiom.", "Cannot be settled without compiling (separate Lean scout). Possibly both true for different theorems.", "open", "file text only", "formal"),
 ("Is the patched Lean statement a faithful formalization of #142?", "lean/Erdos142Patched.lean and lean/README.md: the single sorry is the open formula conjecture; the formula grammar prevents the trivial answer r.", "Our E142-C-0644 / E142-G-0056: the grammar generates the Kalmar-elementary functions, r_k is elementary, so a witness exists for reasons unrelated to #142 and the statement is vacuous in substance.", "Unchanged by the delta (the F03 comment was reworded, the grammar is the same). Needs a human ruling on the answer class; derived objection, not a proof.", "open", "git diff lean/Erdos142Patched.lean", "formal"),
 ("Independence of Astra's replays", "Astra files call the cutoff-27 and cutoff-39 replays independent.", "The cutoff-27 certificates reuse the Neon plateau graph and potential; the cutoff-39 cross-check is by the same seat as the primary.", "Independence holds for our own verifier on the ladder 27..52 only; the other certificates remain single-lineage.", "source-dependent", "reconciled/tools/D2AS_prefix_verifier.cpp", "verification"),
 ("Burer-Vandenbussche values for the linear lift at n = 60 and 70", "Astra notes: 34.2857 and 40.0000 (= 240/7 and 40).", "An LLM page extractor on the same PDF returned 34.6688 and 40.7446.", "Primary table read (tavily extract of the PDF text): CPLEX columns 34.2857 and 40.0000; the augmented Lagrangian column is 34.6688 and 40.7446. Astra is right; the extractor read the wrong column.", "resolved", "Table 2 text extracted 2026-12-01 PT", "prior-art"),
 ("Who owns the saturation theorem for three-term-free sets", "Astra synthesis: due to Csajbok and Nagy.", "Neon/GLM atlas: original interval claim s_3(N) <= 2 sqrt(N) (our E142-X-461).", "The paper exists and treats groups; the interval bound is not in its abstract. Unresolved.", "open", "arXiv:2401.06283 abstract page", "priority"),
 ("White paper name of our dossier", "Astra white paper and claim review: 'the separately reconciled Opus research dossier'.", "Owner's instruction: public name 'Erdos #142 Research Dossier'; not branded as one model.", "Owner decision pending; links depend on the current path.", "open", "D2AS_linkcheck.py output", "provenance"),
]

# ------------------------------------------------------------------ nulls
NULL_HDR = ["local_id", "query_or_target", "where_searched", "date_pt", "result", "implication", "cluster"]
NULLS = [
 ("bounded difference density cutoff exact value beta_3(D) plateau 3/13 2/7 forbidden differences up to D", "Tavily advanced search (8 results)", "2026-12-01", "Nothing relevant: results were Roth-theorem surveys and popular-difference papers; no table of exact beta_3(D) for D >= 18.", "No prior source found for the ladder 27..51; priority stays unverified (not 'new').", "priority"),
 ("Sherali-Adams / Lovasz-Schrijver relaxation of arithmetic-progression-free subsets of {1..n}, value 4n/7", "Tavily advanced search (8 results)", "2026-12-01", "Nothing on the AP instance; only general hierarchy references (Laurent, Charikar notes).", "Prior art for F(N) = 4N/7 is only what the Astra notes cite (Dash 2001, Burer-Vandenbussche 2006); the latter's Table 2 was read and agrees at n = 60, 70.", "prior-art"),
 ("Burer-Vandenbussche Table 2 via Firecrawl query extraction", "Firecrawl scrape, query format", "2026-12-01", "Returned 34.6688 and 40.7446 (a different column); a second call failed with no credits.", "Do not trust LLM table extraction; the primary text gave 34.2857 and 40.0000.", "prior-art"),
 ("Firecrawl and Alexandria calls after the daily credit allowance", "Firecrawl MCP", "2026-12-01", "Insufficient credits error (resets about 15:26 PT).", "Remaining web reads were done with tavily extract/search.", "tools"),
 ("Landman-Robertson exercise 2.6 (mixed van der Waerden w(2,k) parity)", "not fetched", "2026-12-01", "Not read (large PDF).", "Counts in astra-short-intervals remain 'priority unverified'; the values themselves were recomputed for k = 3..8.", "prior-art"),
 ("Dash 2001 thesis Chapter 6 (N/2 barrier)", "not fetched", "2026-12-01", "Not read.", "Prior art for the N/2 PSD witness accepted on the Astra note's citation only.", "prior-art"),
 ("Elsholtz et al. Theorem 1.5 (upper bound 73 for r_5(F_5^3))", "arXiv abstract page", "2026-12-01", "Abstract states only r_5(F_5^3) >= 70.", "Upper bound 73 unverified by us.", "prior-art"),
 ("Interval version of the three-term saturation theorem in arXiv:2401.06283", "arXiv abstract page", "2026-12-01", "Abstract mentions vector spaces and cyclic groups only.", "Attribution to Csajbok-Nagy for the interval claim not supported by the abstract.", "priority"),
 ("MILP for the four-term optimum on the 125 sites of H_5 (is 43 attainable?)", "scipy HiGHS, 3,875 supports, 1500 s limit", "2026-12-01", "Aborted with std::bad_alloc after about 25 minutes; no incumbent or bound returned.", "The H_5 range 42..44 stays unchecked by us; a dedicated search over the two plane-section classes is needed.", "finite-groups"),
 ("Alternative solvers for exhaustive checks (OR-Tools, PySAT, z3)", "local Python 3.12 environment", "2026-12-01", "None installed; scipy HiGHS used instead.", "Our group-maximum checks are solver results without proof certificates.", "tools"),
 ("Replay of Astra's 14.3-million-state potentials (16/55, 25/86, 384/1321, 517/1746)", "own code", "2026-12-01", "Not attempted; no own all-edge checker written in the time box.", "Those bounds remain unreplayed by us (open rows in D2AS_map.csv).", "verification"),
]

# ------------------------------------------------------------------ improvement rows
IMP_HDR = ["id", "file", "location", "class", "severity", "problem", "fix", "effort", "change_kind"]
IMP = [
 ("seats/astra-audit-white-paper/white-paper.md", "abstract and section 3", "issue", "high", "Headline certifies [2/7, 384/1321] at cutoff 27 and lists a denser period as unresolved, although lab/astra_cyclic27 proves beta_3([27]) = 2/7.", "Regenerate md and pdf with the exact value, the ladder 28..51 and the 52..64 bracket.", "M", "edit"),
 ("seats/astra-audit-white-paper/white-paper.pdf", "whole file", "issue", "high", "Binary copy of the stale paper (280 KB); cannot be fixed by text edit.", "Rebuild from the corrected markdown.", "M", "generate"),
 ("seats/astra-audit-white-paper/white-paper.md", "section 6 'Research contributions' and 'Prior papers reviewed'", "concern", "high", "Prints the repository owner's full name and handle in a public file.", "Write 'the repository owner'.", "S", "edit"),
 ("seats/astra-audit-white-paper/white-paper.md", "section 6, Grok paper link", "bug", "low", "Link to ../../grok-dossier/WHITE_PAPER.pdf is dead.", "Link grok-dossier/WHITE_PAPER_edition2.1.pdf.", "S", "edit"),
 ("lab/astra_donor_replay/README.md", "Replay command block", "concern", "medium", "Prints a Windows user-profile Python path and local tool paths (C:/Users/..., Z:/Tools/...).", "Use $env:PYTHON and placeholder variables.", "S", "edit"),
 ("lab/astra_prefix_density/README.md", "table of upper-graph histories", "issue", "low", "Column of 285,000 / 549,103 / 2,978,184 / 4,350,322 does not match receipt.tsv (45,380 / 84,914 / 426,213 / 600,826) and the state space is unnamed; stale 3/13 <= beta <= 61/250 row beside the exact banner.", "Name the state space or delete the old table; mark the 61/250 row as history.", "S", "edit"),
 ("lab/astra_step27/README.md", "end of 'A numerical gap'", "issue", "medium", "Says neither estimate determines the exact value at cutoff 27; superseded by lab/astra_cyclic27.", "Add a forward pointer.", "S", "edit"),
 ("lab/astra_step27_lower/README.md", "last paragraph", "issue", "medium", "'The unrestricted optimum at cutoff 27 remains undetermined here' and the CP-SAT table are superseded; solver INFEASIBLE statuses have no certificate.", "Point to the exact certificate; mark the table as history.", "S", "edit"),
 ("lab/astra_multilag/README.md", "opening paragraph and 'Replay'", "issue", "medium", "Presents [2/7, 384/1321] as the certified interval; stale after the exact value.", "Add a superseded-by note.", "S", "edit"),
 ("lab/astra_phase_breaks/README.md", "opening paragraph", "issue", "medium", "Same staleness; the 16/55 and 25/86 bounds are for the step sets [19]+{27} and [19]+{21,27}, the sentence 'applies to [27]' reads as the final answer.", "Add a superseded-by note.", "S", "edit"),
 ("seats/astra-sparse-differences.md", "A7, A8, A9", "issue", "medium", "Three entries bracket cutoff 27 and none mentions the exact value.", "Add one line with the exact value and the ladder.", "S", "edit"),
 ("seats/astra-ledger-repair.md", "section 'Deduplication replay' last sentences", "issue", "medium", "'The exact density at cutoff 27 remains open.' is false at the cut-off.", "Edit to 'was open at this date; see astra_cyclic27'.", "S", "edit"),
 ("seats/astra-research-synthesis.md", "four-term paragraph", "issue", "medium", "Four-term cutoff-22 bracket [11/27, 7/16] stale against 16/39.", "Replace by 16/39 with the certificate pointers once verified.", "S", "edit"),
 ("seats/astra-research-synthesis.md", "Eshkol paragraph", "issue", "low", "'Exactly 68 same-family joins are legal' counts the identity continuations (56 of 68).", "Say 12 genuine seams plus 56 trivial continuations.", "S", "edit"),
 ("seats/astra-research-synthesis.md", "Saturation theorem credit", "concern", "medium", "Credits Csajbok-Nagy (arXiv:2401.06283, groups and cyclic groups) for a saturation theorem on intervals without showing the interval statement.", "State exactly which theorem of the paper is meant.", "S", "edit"),
 ("seats/astra-claim-review.md", "six links to research_notes/Erdos 142 Opus research dossier/...", "concern", "medium", "Links hard-wire our dossier's current path and old name.", "After the owner's rename update all links together (also white paper and figures README).", "S", "edit"),
 ("lab/astra_audit/figures/README.md", "link to the dossier", "concern", "low", "Same hard-wired path.", "Update with the rename.", "S", "edit"),
 ("lean/README.md", "file table", "issue", "medium", "Lists four of 13 default targets; toolchain differences (4.35.0 core-only vs 4.33.1 + Mathlib) not stated; axiom wording disagrees with FiniteFrontier.lean.", "Generate the table from lakefile.toml and the real #print axioms output.", "M", "generate"),
 ("lean/Debug.lean", "whole file", "issue", "low", "Unreferenced scratch file with #eval lines tracked in the project.", "Delete or move to lab/.", "S", "delete"),
 ("lean/Cutoff23Plateau.lean", "theorem exact_of_upper", "concern", "medium", "Density equality is conditional on Upper 23 166 which is an external certificate, but the frontier text quotes 11/27 as proved.", "Add a docstring 'conditional on the certificate replayed by lab/cutoff23-26' and print the hypothesis in VerifyFiniteAxioms.", "S", "edit"),
 ("lean/Erdos142Patched.lean", "erdos_142_patched", "error", "medium", "Statement is not Erdos #142 (E142-G-0056 / E142-C-0644: elementary grammar includes exact r_k, so the sorry is true for unrelated reasons).", "Add a warning docstring or restrict the grammar so that r_k provably is not a member.", "M", "edit"),
 ("lab/astra_heisenberg/README.md", "Exhaustive certificate for 32", "hole", "medium", "Upper bound 32 for H_4 rests on one C++ search of 1.02e9 nodes.", "Add a CNF (832 supports, cardinality 33) and a DRAT/LRAT proof checked by drat-trim; our MILP confirms 32 (gap 0).", "M", "add"),
 ("lab/astra_heisenberg/z8_square.md", "proof of 28", "hole", "medium", "Same single-program exhaustion for (Z/8)^2; MILP optimum 28 in 93 s agrees.", "Same SAT certificate.", "M", "add"),
 ("lab/astra_heisenberg/five.md", "reduction for sizes 43 and 44", "gap", "low", "Exact optimum 42..44 unresolved; the two plane-section classes are given.", "Exhaust the two classes with own code or SAT.", "M", "add"),
 ("lab/astra_audit/trace-replay.tsv", "all 312 rows", "gap", "medium", "Digests only; the DRAT proofs and logs are in a private archive.", "Publish compressed proofs or a pinned regeneration script.", "L", "generate"),
 ("lab/astra_lasserre2", "block*.json certificates", "gap", "low", "Three rational Gram certificates replayed only by their own checker.", "Add an exact-fraction replay in a second language.", "M", "add"),
 ("lab/astra_sa_blocks/certificates.json", "15 dual certificates", "gap", "low", "Replayed only by lab/astra_sa_blocks/check.py; our LP reproduces the values to 1e-7 but not the exact duals.", "Add an independent exact replay.", "S", "add"),
 ("lab/astra_psd_onset/dual_bounds.json", "seven duals", "gap", "low", "Same single-checker status.", "Same.", "S", "add"),
 ("lab/astra_step27/replay.py; astra_phase_breaks/replay.py; astra_multilag/replay_local.py", "all-edge checks", "concern", "medium", "All three share the 14.3-million-state cutoff-19 graph code; the claim of independent replay rests on one lineage.", "Add a checker with a different state encoding (e.g. 2D-gap histories as in our D2AS_prefix_verifier.cpp).", "L", "add"),
 ("lab/astra_cyclic27/orbits.py", "closure graph", "gap", "low", "Exhaustiveness of 'exactly two orbits' depends on one search; our count settles periods <= 49 only.", "Add a second derivation (e.g. zero-slack cycles of the jump-history graph).", "M", "add"),
 ("lab/astra_step27_lower/search.py", "CP-SAT table in README", "issue", "low", "INFEASIBLE statuses have no certificate and are moot.", "Mark as history; keep --verify-only.", "S", "edit"),
 ("seats/astra-claim-review.md", "snapshot digest table and CC1", "gap", "low", "Digests identify a private snapshot; path-level lists are not public.", "Publish a path/SHA-256 list for the public tree.", "M", "generate"),
 ("seats/astra-*.md; lab/astra_*/README.md", "file headers", "concern", "low", "No model ID or run date in the files; attribution is by lane label.", "Add 'Prepared by <model ID>, <date> PT' headers.", "S", "edit"),
 ("lab/astra_complement/README.md; census.tsv", "N = 39 and 40 rows", "gap", "low", "Fine as is (our recount matches all 40 rows); suggest a regression test that runs the count to N = 40.", "Add the test.", "S", "add"),
 ("lab/astra_heisenberg/README.md", "Lean section", "issue", "low", "Names Lean 4.33.1 with a Mathlib commit while the rest of the Lean lane is 4.35.0 core-only.", "State why and add the toolchain file for that folder.", "S", "edit"),
]
