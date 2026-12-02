# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-white), 2026-12-01 PT.
# gen_map.py - data tables for D2PW_map.csv. Model names are copied from the pack's own text (never guessed).
# Row tuple: (artifact, model_as_named_in_pack, claim, key, verdict, reference, evidence, finding_class, decision)
# key may be "K:<global_id of an existing 93 ledger row>" to reuse that row's dedup_key verbatim.

GLM = "OpenCode Go GLM 5.3 Abliterated Max (pack editor and Part I author, per the pack)"
AS = "Astra 6.2 (Codex/GPT per the pack)"
NE = "Neon 4 (per the pack; 'Antigravity / Neon' in App U)"
GR = "Grok (per the pack)"
MC = "MCode (MiniMax per the pack)"
OP = "Claude Opus 5.5 via Antigravity (per App S of the pack)"
T555 = "555tery (external author, replayed by the Astra seat)"
OWN = "repository owner (human) and the pack build"
WP = "white-paper/ERDOS_142_ATLAS.md"
LD = "papers/local-density/ERDOS_142_WHITE_PAPER.md"
AA = "seats/astra-audit-white-paper/white-paper.md"
V2 = "own recomputation d2pw_checks_v2.py (log d2pw_v2_rerun_log.json)"
V3 = "own check d2pw_checks_v3.py"

R = []
def add(*t):
    assert len(t) == 9, t
    R.append(t)

# ---------------- I. frontier and literature (Part I, App H) ----------------
add(WP + " 1.2, 4.1, App E M01", GLM, "Raghavan 2026 (arXiv 2603.27045v3 Thm 1.4): r_3(N) <= N exp(-c (log N/log log N)^(1/6)); the 1/9 frontier is superseded for k=3.",
    "BOUND|k=3|upper|Raghavan2026v3-Thm1.4|N*exp(-c*(log N/log log N)^(1/6))", "agree", "E142-C-0027; E142-C-0115; E142-C-0145",
    "Same statement as our ledger (v3 Thm 1.4 form, not the weaker abstract form C-0145). Preprint with printed errors in Thm 4.9 / Lemma 4.4 (our G-0013, G-0100); the pack keeps 'unrefereed'.", "", "adopted")
add(WP + " 1.2, 14.1", GLM, "1/6 <= liminf log G_3/log log N <= limsup <= 1/2 for G_3=log(N/r_3(N)); the exponent limit itself is open.",
    "K:E142-C-0027", "agree", "E142-C-0027; E142-C-0106", "Conditional on Raghavan v3 Thm 1.4; our C-0106 keeps the refereed window 1/12..1/2 separate. Pack words it as the unconditional window, which over-states: it is unconditional only if Raghavan holds.", "issue", "adopted")
add(WP + " 4.1, App H S28", GLM, "Kiral (Zenodo 24643030, 2026-11-29, AI-generated) claims r_3(N) <= C N exp(-c (log N)^(1/6)); unverified.",
    "K:E142-C-0142", "agree", "E142-C-0142; E142-C-0143; E142-G-0862", "Pack labels it W tier / unverified, as we do.", "", "adopted")
add(WP + " 1.1, 5.2, 16", T555, "555tery's locally replayed construction gives r_3(N) >= N exp(-C sqrt(log N)) eventually for every C > 2 sqrt(ln(250/73)) = 2.219010; EHPS gave 2 sqrt(ln(24/7)) = 2.220039.",
    "K:E142-C-0059", "agree", "E142-C-0059; E142-C-0015", "Arithmetic recomputed: 2.21901012 and 2.22003935 (d2pw v2 'arithmetic'); 250*7 < 24*73 holds. External Lean theorem not rerun by us.", "", "adopted")
add(WP + " 5.2", GLM, "Constants table: Behrend 2.828 (base 2) = 2.354 (natural), EHPS 2.667 = 2.220039, 555tery 2.219010.",
    "K:E142-C-0050", "agree", "E142-C-0050; E142-C-0687", "Natural-log conversion c = C sqrt(ln 2) re-evaluated (behrend_natural 2.3548, base2_ehps 2.6665).", "", "adopted")
add(WP + " 4.2, App D 5", GLM, "OpenAI 2026 paper claims r_k(N) <= C_k N exp(-c_k (log N)^eps_k) for all k>=3 (paper-only); its Lean proves only exp(-c (log log N)^(1+eta)); this is Erdos #3 not #142.",
    "K:E142-C-0257", "agree", "E142-C-0257; E142-C-0174; E142-C-0544", "Matches our evidence split (paper-only vs Lean). The pack repeats 'not digested by a human reader' (teorth note).", "", "adopted")
add(WP + " 4.1", GLM, "Frontier table: Roth 1953, Sanders 2011, Bloom-Sisask 2020, Kelley-Meka 2023 (1/12), Bloom-Sisask 2023 (1/9), Raghavan 2026 (1/6).",
    "K:E142-C-0130", "agree", "E142-C-0130; E142-C-0126; E142-C-0124", "Exponents agree with our ledger; Sanders loglog exponent is printed as 5 in the pack (our G/B006 note: 6 after Bloom 2016) - see D2RB-I-001.", "", "adopted")
add(WP + " 1.3, 5.1", GLM, "k=4: r_4 <= N/(log N)^c (Green-Tao 2017); k>=5: LSS N/exp((log log N)^(c_k)); lower N exp(-C_k (log N)^(1/ceil(log2 k))).",
    "K:E142-C-0186", "agree", "E142-C-0182; E142-C-0255; E142-C-0224", "Same bounds as our ledger.", "", "adopted")
add(WP + " 7.1, App H S25-S27", GLM, "Morris-Ortega-Rue (arXiv 2607.17746): log2 I_k(N) = Theta_k(r_k(N)); Pollard-Codex: ratio -> 1 on a log-density-one set.",
    "K:E142-C-0536", "agree", "E142-C-0536; E142-C-1157", "Pollard-Codex is v1 on projectdiderot, no certificates (our C-1171); pack labels it S tier.", "", "adopted")
add(WP + " 2.5", GLM, "Szekeres 1936 formula conjecture disproved six years later; nobody has proposed a candidate formula in print since (reported).",
    "HIST|k=3|Szekeres-1936-conjecture|erdosproblemaday-white-whale|conjectured formula disproved about 1942; no printed candidate since", "unverifiable", "none in 93 (E142-G-0058 is about 'unattackable')",
    "Sole source is a weak secondary page (App H S50); we did not fetch it (forbidden host class for the main site; secondary page not read).", "", "open: read Szekeres/Erdos-Szekeres primary reference")
add(WP + " 2.5 (i), App N", GLM, "Opposite-regime table: r_k(N)=N (N<k); N-1 (k<=N<=2k-2, 2k-N maximizers); N=2k-1: N-1 (k odd, 1 maximizer) or N-2 (k=2m, 3m(m+1)/2 maximizers); N=2k: N-2 with ceil(k/2)^2 maximizers.",
    "VALUE|k=*|opposite-regime-table|AtlasWP2026-ABDY|r_k(N) for N<=2k with maximizer counts", "new-to-us", "none in 93",
    V2 + " section opposite_regime: exhaustive for k=3..8, N<=2k (66 pairs), value and count match the table with no mismatch; algebra of the 3m(m+1)/2 count re-added by hand.", "", "adopted")
add(WP + " App I (Outcomes)", GLM, "'The opposite regime has the clean theorem r_k(N)=N-1 for k >= ceil((N+1)/2)'.",
    "VALUE|k=*|opposite-regime-clean-theorem|AtlasWP2026-AppI|r_k(N)=N-1 for k>=ceil((N+1)/2)", "error-in-model", "none in 93",
    "False at N=2k-1 with k even: r_4(7)=5, r_6(11)=9, r_8(15)=13 (d2pw v2 counterexamples). The pack corrects this in Part I 2.5, App N and App Q errata but leaves the false sentence in App I.", "error", "open: delete or correct the App I sentence")
add(WP + " App N, App R", GLM, "Eshkol/Python counts: (N,k)=(7,4): 128 subsets, 103 admissible, max 5, 9 maximizers; (9,5): 512/456/8/1; (11,6): 2048/1912/9/18; (15,8): 32768/32084/13/30; total 35,456.",
    "COMPUTE|k=*|endpoint-census|AtlasWP2026-AppR|N=7,k=4 .. N=15,k=8: 35,456 subsets", "agree", "none in 93", V2 + " opposite_regime: all four rows and the total 35,456 reproduced exactly.", "", "adopted")
add(WP + " App N ABDY2", AS, "Independent checker covers 3<=k<=50, 1<=N<=2k: 2,544 pairs and 99 stored experimental values.",
    "COMPUTE|k=*|abdy2-pairs|AtlasWP2026|2544 pairs", "partly", "none in 93", "2,544 = 2*(3+...+50) re-added; our recomputation covers k<=8 only (66 pairs); the k up to 50 run was not repeated.", "", "open: rerun lab/astra_boundary/check.py in a sandbox (not our code to run)")

# ---------------- II. D-flow theory ----------------
add(WP + " 3.1, App U 'Which statements Lean proves'", GLM, "Sandwich: r_k(n)/(n+D) <= beta_k(D) <= r_k(m)/m for 1<=m<=(k-1)(D+1); hence 1 <= delta(L_D)/beta_k(D) < k/(k-1).",
    "BOUND|k=*|cutoff-sandwich|AtlasWP2026+RZ2010|r_k(n)/(n+D)<=beta_k(D)<=r_k(m)/m for m<=(k-1)(D+1)", "agree", "E142-C-1675; E142-C-1648",
    V2 + " constants_from_oeis: all 101 ladder entries (k=3: 51, k=4: 26, k=5: 24) satisfy the sandwich against the OEIS b-files; none violated; monotone.", "", "adopted")
add(WP + " 2.2, 2.3", GLM, "Scale comparison: delta(L_D)/beta_k(D) -> 1 outside a set of D of logarithmic density zero (prior work SCALE_COMPARISON.md).",
    "K:E142-C-1185", "unverifiable", "E142-C-1185; E142-C-1675", "Not rederived here; the proof lives in a prior file (our ledger: not-checked/reported). Pack states 'partial commutation theorem'.", "", "open: check the harmonic-window argument in SCALE_COMPARISON.md")
add(WP + " 3.5, App C R5", GLM, "State-space identity: the reachable state set of the k=3 bounded-difference automaton at cutoff D has exactly I_3(2D) elements; D=1..16: 4, 13, 40, ..., 1,794,256.",
    "COMPUTE|k=3|state-space-identity|AtlasWP2026-R5|reachable states at cutoff D = I_3(2D) = #3-AP-free subsets of [2D]", "agree", "E142-C-0705; E142-C-0746",
    "Proof sketch re-derived (window of 2D bits contains only differences < D; any 3-AP-free subset of [2D] is reachable). Values reproduced from OEIS A334187 row sums (I3_2D_matches_published_states true). Labelled 'discovered by dedupe' without a prior-art check (see D2PW-G).", "", "adopted")
add(WP + " 3.5 item 2", GLM, "Full-history graph has 7,207,773 states at D=18 and 14,273,328 at D=19; D=19 edges 19,925,242.",
    "K:E142-C-0746", "agree", "E142-C-0746; E142-C-0744; E142-C-0705", "I_3(36)=7,207,773, I_3(38)=14,273,328, I_3(39)=19,925,242 from A334187 rows (d2pw v4 I3_values).", "", "adopted")
add(WP + " 3.3", GLM, "beta_3(12)=56/177: certificate graph 96,847 states and 140,840 allowed transitions; period 177, 56 occupied; first allowed progression step 13; reoptimising at cutoff 13 gives 6/19, difference 2/3363.",
    "K:E142-C-0470", "agree", "E142-C-0470; E142-C-0465; E142-C-0737",
    "96,847 = I_3(24) and 140,840 = I_3(25) (d2pw v4); closure at D=12 gives intercept 632 (RZ sanity value, our C-0737); 56/177-6/19 = 2/3363.", "", "adopted")
add(WP + " 3.2, App K", GLM, "Exact beta_3(D), D=1..18: 2/3, 2/3, 1/2, 4/9 (4-8), 2/5, 4/11, 1/3, 56/177, 6/19 (13-18).",
    "K:E142-C-0465", "agree", "E142-C-0465; E142-C-0459; E142-C-0464", "Same ladder as ours; D=14..18 priority now correctly attributed (printed to 17, extended by the period-19 word).", "", "adopted")
add(WP + " 3.3, App K, App Q", NE, "beta_3(D)=8/27 for 19<=D<=26 (14,273,328 vertices, 19,925,242 edges; one weight-8 period-27 word survives to 26); 81 maximizing orbits.",
    "K:E142-C-0458", "agree", "E142-C-0458; E142-C-0461; E142-C-0463", V2 + ": witnesses k3_p27 (both words) legal through 26, first bad 27; Z27 exhaustive: 2187 eight-sets, 81 rotation classes, no nine-set. Upper bound: label-correcting closure at D=19 slope 8/27 closes at intercept 104 in 0.03 s (32,269 positive-prefix states) and at D=26 also at 104 (d2pw_more_log.json), matching our C-0003 and the pack's 14,273,328-state graph result without that graph.", "", "adopted")
add(WP + " 3.3 (cutoff 27), App P, App Q", AS, "beta_3(27)=2/7: 7 f_27(n) <= 2n+30 (strict-prefix argument, 79,685 words incl. empty, one survivor at length 62, none at 63); period-28 word attains it.",
    "DENSITY|k=3|beta_3(D=27)|AtlasWP2026-AstraCyclic27|2/7 exactly; 7 f_27(n)<=2n+30", "new-to-us", "E142-C-0462 (our bracket [2/7,25/86]); E142-G-1011; E142-X-536",
    V2 + " ladder_upper_k3: words mode D27 CLOSED, max score 30, total 79,685, last length 62, one word at the last length; witness k3_p28 legal through 27. Supersedes our open bracket.", "", "adopted")
add(WP + " 3.3, App Q", AS, "Two maximizing period-28 orbits at cutoff 27 (words 0000000000000011011000011011 and 0000010001100010000010100101), related by x -> 23x mod 28.",
    "CONSTRUCT|k=3|beta_3(27)-maximizers|AtlasWP2026|two period-28 orbits, x->23x mod 28", "new-to-us", "none in 93", "d2pw v4: both words have 8 ones, first bad step 28, x->23x maps the first onto the second exactly, and the first is a translate of {0,1,3,4,9,10,12,13}. 'Every maximizing measure is a convex combination of the two' not rechecked.", "", "adopted")
add(WP + " 3.3, App Q", AS, "beta_3(28)=8/29 (29 f_28(n) <= 8n+136; 285,079 words, 3 at length 68); beta_3(29..36)=10/37 (37 f <= 10n+182); beta_3(37..38)=10/39 (39 f <= 10n+214).",
    "DENSITY|k=3|beta_3(D=28..38)|AtlasWP2026|8/29 at 28; 10/37 at 29-36; 10/39 at 37-38", "new-to-us", "none in 93",
    V2 + ": D28 words 285,079, last length 68, 3 words, intercept 136; D29 closed at 182; D37 closed at 214; intercepts equal q*r3(41)-p*41 from OEIS (k3_intercepts_match true). Extra runs (d2pw_more_log.json): D36 closes at 182 and D38 at 214 with the same slopes. Lower sides: witness k3_p29 legal through 28; exhaustive cyclic capacities cap_3(Z_29)=8, cap_3(Z_37)=10, cap_3(Z_39)=10 (cyc_cap.py) give periodic words legal through steps 28, 36, 38.", "", "adopted")
add(WP + " 3.3, App K, App T", AS, "beta_3(D)=3/13 for 39<=D<=51; 13 f_39(n) <= 3n+85; 12 residues mod 52 {0,1,3,7,8,10,18,32,37,38,41,43} avoid every nonzero step; length-41 word attains 85.",
    "DENSITY|k=3|beta_3(D=39..51)|AtlasWP2026-AstraCutoff39|3/13; 13 f_39(n)<=3n+85", "new-to-us", "none in 93; E142-G-0628 (extension beyond D=18 needs memory)",
    "Own strict-prefix enumeration at D=39 (run_d39.py, pinned prefix_k3): CLOSED, max score 85, last non-empty length 242 with 2 words (so empty at 243), 90,815,969 histories counted over all levels; exhaustive cap_3(Z_52)=12 and cap_3(Z_39)=10; App T python snippet run verbatim: hits == [0]*51+[12]; length-41 word has 16 ones, 13*16-3*41=85. Matches the pack's layer facts exactly.", "", "adopted")
add(WP + " App Q, App J", NE, "Intermediate: beta_3(39) <= 4/17 (17 f_39(n) <= 4n+108, 5,926,046 inequalities); earlier [3/13, 61/250].",
    "BOUND|k=3|beta_3(D=39) upper|Neon2026-4/17|17 f_39(n)<=4n+108", "agree", "none in 93", "Own enumeration at D=39 with slope 4/17 closes at intercept 108 (run_d39.py).", "", "adopted")
add(WP + " 3.3, App P, App Q", AS, "11,481,450 stored histories, 11,504,656 queue visits and 11,503,082 inequalities at D=39.",
    "COMPUTE|k=3|D39-verifier-counts|AtlasWP2026|11481450 histories; 11503082 inequalities", "unverifiable", "none in 93", "Their jump-to-next-one graph is a different state space from our dominance enumeration; counts not reproduced (we do not run their code).", "", "open: run their check.cpp in a sandbox or write a jump-graph checker")
add(WP + " 3.3, App P, App Q", NE, "At cutoff 52 the 3/13 plateau ends: 48 f_52(n) <= 11n+317 (16,132,384 inequalities), so beta_3(52) <= 11/48 < 3/13.",
    "BOUND|k=3|beta_3(D=52) upper|Neon2026-cutoff52|48 f_52(n)<=11n+317", "unverifiable", "none in 93; E142-G-1011", "Not rerun: history graph of about 16 million states exceeds our check budget; the value is consistent with the sandwich (D52_bracket_in_sandwich true).", "", "open: independent strict-prefix run at D=52 (needs a compiled enumerator)")
add(WP + " 3.3, App Q 'What can be said at cutoff 52'", AS, "Period-65 weight-14 word {0,3,11,12,16,23,27,28,36,39,41,47,57,63} proves beta_3(D) >= 14/65 for 52<=D<=64; fails at step 65 (14 triples).",
    "DENSITY|k=3|beta_3(D=52..64)|AtlasWP2026-period65|>=14/65 (witness)", "new-to-us", "none in 93", V3 + " snippets: zero hits for steps 1..64, 14 at step 65; 65*64=4160 checks; also cap_3(Z_65)=14 in A304884.", "", "adopted")
add(WP + " App K, abstract", GLM, "Exact ladder through 51 has 13 strict decreases and 14 constant runs; drops 6/19->8/27 = 10/513 = (295/9) * 2/3363; 3/13-11/48 = 1/624; bracket width 43/3120.",
    "META|k=3|ladder-arithmetic|AtlasWP2026|13 decreases, 14 runs; drops 10/513, 1/624, 43/3120", "agree", "none in 93", V2 + " arithmetic and " + V3 + " beta_arith: all fractions reproduced.", "", "adopted")
add(WP + " App K 'Doubling the cutoff'", AS, "beta_3(2D)/beta_3(D) exact for D<=25 (81/104 for D=20..25); seven enclosures for D=26..32 from the period-65 witness and the 11/48 certificate.",
    "DENSITY|k=3|doubling-ratios-D1..32|AtlasWP2026-AstraDoubling|25 exact ratios; 7 enclosures", "partly", "none in 93", "All 25 ratios and the D=26..29 intervals recomputed from the ladder (doubling_exact_matches_published true); enclosures depend on the unrerun 11/48 certificate.", "", "adopted")
add(WP + " abstract, App U Table 1", GLM, "71 additional exact (k,D) entries beyond Raff-Zeilberger's printed table (34 + 18 + 19); printed table ends at D=17 (k=3), 8 (k=4), 5 (k=5).",
    "K:E142-C-1183", "agree", "E142-C-1183; E142-C-1071", "Table range matches our primary read (ledger verified); sum 34+18+19=71 re-added. Today's re-fetch of arXiv 0907.2831 gives the PDF text but the table is an image (null N-001).", "", "adopted")
add(WP + " 3.6, 3.7, App U", MC, "Roth escape: for 1<=D<=16 except D=12 the certified extremizer is a genuine 3-AP-free cyclic set; at D=12 the 56/177 word contains a step-13 triple; max over p>=13 of cyclic 3-AP-free density is 6/19 (cap_3(Z_13)=4, cap_3(Z_19)=6).",
    "DENSITY|k=3|roth-escape-D12|MCode2026-MC03|56/177 - 6/19 = 2/3363", "agree", "E142-C-0465; E142-C-0470", "Lifting argument re-derived (cyclic triple-free set of period p>13 avoids steps 1..13); cap_3 values for Z_7, Z_13, Z_19, Z_27, Z_28 recomputed exhaustively (cyc_cap.py: 3, 4, 6, 8, 8).", "", "adopted")
add(WP + " 3.7 Limits, App U Table 3", MC, "MCode cyclic cache has 52 numeric values among 58 periods 3..60; null at 53,55-59 and 177; Grok gives 11, 12, 13 at p=53, 59, 61 (A304884).",
    "COMPUTE|k=3|cyclic-cache-coverage|MCode2026|52 of 58 periods", "partly", "none in 93", "A304884 b-file (today) gives a(53)=11, a(59)=12, a(61)=13 (d2pw v2 arithmetic). The 52/58 count of the cache itself was not recounted.", "", "adopted")
add(WP + " 3.4", GLM, "Conjectures D1 (log(1/beta_k(D)) = (c_k+o(1))(log D)^(1/ceil(log2 k))) and D2 (slow variation beta_k(floor(cD))/beta_k(D) -> 1).",
    "HYP|k=*|D1-D2-bounded-difference-decay|AtlasWP2026|D1 decay law; D2 slow variation", "agree", "E142-C-1553; E142-C-1675", "Labelled conjecture / our synthesis; no evidence beyond finite ladders. Pack itself notes the fits cannot discriminate (App K Interpretation).", "", "adopted")
add(WP + " 5.1", GLM, "O-C1 digital staircase: r_k(N) = N exp(-(c_k+o(1))(log N)^(1/ceil(log2 k))), 'our synthesis, not a published theorem'.",
    "HYP|k=*|O-C1|AtlasWP2026|exponent 1/ceil(log2 k), constant c_k>0", "agree", "E142-C-0234", "Correctly labelled; our ledger records only the upper constraint eps<=1/ceil(log2 k).", "", "adopted")

# ---------------- III. k=4 and k=5 ----------------
add(WP + " App P, App Q, App U", NE, "Four-term ladder: beta_4(11)=27/56, beta_4(12..13)=33/70, beta_4(14..16)=8/17, beta_4(17..21)=5/11 (upper replays of 55,983 / 345,301 / 64,097 / 424,194 inequalities).",
    "DENSITY|k=4|beta_4(D=11..21)|AtlasWP2026-Neon-Grok|27/56; 33/70; 8/17; 5/11", "partly", "E142-C-0476 (ours stops at D=6); E142-C-1718",
    V2 + " closure: upper bounds at D=7, 9, 11, 12, 14, 17 close (intercepts 28, 28, 215, 278, 68, 50); witnesses p17 (8/17, legal to 16), p22 (5/11, legal to 21), p56 (27/56, first bad 12) verified; the left-endpoint upper bounds are the ladder values. Right-endpoint witnesses for 12-13 (period 140) not available to us.", "", "adopted")
add(WP + " 1, App Q, App U", AS, "beta_4(22)=16/39: period-78 word with 32 ones legal through 22 (first bad step 23), 39 f_{4,22}(n) <= 16n+236 sharp at n=34 (20 sites).",
    "DENSITY|k=4|beta_4(D=22)|AtlasWP2026-AstraCutoff22|16/39; 39 f<=16n+236", "new-to-us", "none in 93; E142-X-536 neighbours",
    V2 + ": witness k4_p78 weight 32, first forbidden step 23; intercept 236 = 39*20-16*34 equals the OEIS r_4(34)=20 value (k4_intercepts_match true). The all-length upper inequality (811,806,470 visits) was not replayed.", "", "open: independent strict-prefix run for k=4, D=22 (66-bit history)")
add(WP + " 1, App Q, App U", AS, "beta_4(23..26)=11/27 (27 f_{4,23}(n) <= 11n+166; period-27 word legal through 26, fails at 27 in a prefix of length 82); beta_4(27) open.",
    "DENSITY|k=4|beta_4(D=23..26)|AtlasWP2026-AstraCutoff23|11/27; 27 f<=11n+166", "new-to-us", "none in 93",
    V2 + ": k4_p27 weight 11, first forbidden step 27; 166 = 27*20-11*34 with r_4(34)=20. Upper certificate (1,072,566,147 nodes) not replayed.", "", "open: independent strict-prefix run for k=4, D=23")
add(WP + " App Q 'Longer progressions', App U", GLM, "Earlier four-term brackets at D=22: 7/16, 13/31, 18/43, 23/55 (intercepts 82, 178, 248, 318) are superseded by 16/39; Lean arithmetic of the integer-bound crossovers (n=77, 78, 65, 1324, 2344).",
    "BOUND|k=4|beta_4(22) superseded brackets|AtlasWP2026|7/16;13/31;18/43;23/55 -> 16/39", "agree", "none in 93", V2 + " arithmetic: four22_integer_bounds reproduces the printed crossover values; intercepts match q*r_4(34)-p*34; chain 11/27<=16/39<=23/55<=7/16.", "", "adopted")
add(WP + " 3.2, App U", MC, "beta_4(7)=beta_4(8)=6/11 and beta_5(6)=11/17 (values past the published range).",
    "K:E142-C-1718", "agree", "E142-C-1718; E142-C-0476", V2 + " closure: k4 D=7 and D=9 close at intercept 28 = OEIS lower bound; k=5 D=6 consistent with the sandwich.", "", "adopted")
add(WP + " App Q, App U", AS, "beta_5(D)=16/25 for 7<=D<=24: 25 f_{5,D}(n) <= 16n+96; period-25 word 1110110101111011110001001 (16 ones, first bad step 25); constant 96 sharp at n=19 ([1,19] minus {5,10,15}).",
    "DENSITY|k=5|beta_5(D=7..24)|AtlasWP2026-AtlasReview|16/25; 25 f<=16n+96", "new-to-us", "E142-C-0479 (ours stops at D=5)",
    V2 + " closure: k5 D=7 CLOSED with intercept 96 (label-correcting closure, no positive cycle); witness k5_p25 legal through 24; [1,19]\\{5,10,15} is 5-AP-free (k5_len19); controls (3/5, 5/8 at D=7) do not close.", "", "adopted")
add(WP + " App Q, App U", AS, "beta_5(25): 8 f_{5,25}(n) <= 5n+42 sharp at n=94; 1,017,956 positive-prefix words incl. empty, first empty level 103; period-27 word (weight 15) gives 5/9 <= beta_5(D) <= 5/8 for D=25, 26.",
    "DENSITY|k=5|beta_5(D=25..26)|AtlasWP2026|5/9<=beta<=5/8; 8 f<=5n+42", "new-to-us", "none in 93",
    V2 + " five_term: words mode D25 CLOSED, max 42, total 1,017,956, first empty 103, equality length 94 (64 ones in length 94: 8*64-5*94=42); witness k5_p27 weight 15 legal through 26.", "", "adopted")
add(WP + " App Q, App U", GLM, "Lorenz and Stephanie Halbeisen (2005) published cyclic capacities 16 at period 25 and 15 at period 27 for 5-term progressions; the atlas period-27 word is an affine copy of their set.",
    "SOURCE|k=5|Halbeisen-cyclic-capacities|HalbeisenHalbeisen2005-ElemMath60|alpha(25,5)=16; alpha(27,5)=15", "agree", "none in 93",
    "Primary read 2026-12-01: Elem. Math. 60 (2005) 114-123 'Avoiding arithmetic progressions in cyclic groups' by Lorenz & Stephanie Halbeisen exists (repeated terms allowed in their definition). Own exhaustive search (cyc_cap.py): alpha(25,5)=16, alpha(27,5)=15; k5_p27 is the affine image 17S+17.", "", "adopted")

# ---------------- IV. relaxations ----------------
add(WP + " 1 (SA), abstract", AS, "First Sherali-Adams linear lift on triple hypergraph: optimum 4N/7 for every N>=11; N=10 exact 166/29; Burer-Vandenbussche Table 2 values 34.2857 (60) and 40.0000 (70) agree.",
    "BOUND|k=3|SA-first-lift|AtlasWP2026-AstraFullSA|4N/7 for N>=11", "partly", "E142-C-1353 (LP only certifies fractional value)",
    "Numbers 240/7=34.2857 and 280/7=40 reproduced; the LP optimum itself was not recomputed; Burer-Vandenbussche is credited in the pack.", "", "open: exact-rational LP check (small N)")
add(WP + " 1, App M", AS, "First lift plus PSD: limiting density exactly 1/2; first strict separation at N=15 (SDP <= 17/2, LP 60/7); center cut 25/3 <= G(15) <= 433/51.",
    "BOUND|k=3|SA-PSD-first-lift|AtlasWP2026-AstraPSD|limit 1/2; separation at N=15", "partly", "none in 93", "60/7 = 4*15/7 checked; the 1/2 window proof and the 17/2 bound were read, not recomputed.", "", "open: rerun lab/astra_psd_onset checker (sandbox)")
add(WP + " App M 1-2", NE, "Pure linear second-round SA: first crossing below N/2 at N=17 (<= 20715833/2500000); N=18 (43538257/5000000), N=19 (22829073/2500000); limit <= 22829073/47500000.",
    "BOUND|k=3|SA-round2|AtlasWP2026-Neon|crossing at N=17; limit<=22829073/47500000", "partly", "none in 93", "Per-site values 0.487431, 0.483758, 0.480612 recomputed; certificates not re-verified (the pack's zero-dependency verifier is theirs).", "", "open: run neon4-dossier/lab/verify_sa_round2_certs.py in a sandbox")
add(WP + " App M item 3", NE, "'worst finite excess max_{r<=18}(SA_R2(r) - r/2) = 1 at r=14' and, with 19-blocks saving 0.3683708, SA_R2(N) < N/2 for every N>=57 (three blocks save >1.105>1).",
    "BOUND|k=3|SA-round2-N>=57-argument|AtlasWP2026-AppM|max excess 1; N>=57", "disagree", "none in 93",
    V3 + " appM_blocks: SA_R2(5) >= r_3(5) = 4, excess 3/2 > 1 (and the table gives 3/2 at r=5); three 19-blocks plus 5 gives 31.395 > 31 at N=62. The conclusion N>=57 survives: a dynamic program over subadditive partitions with the paper's own block values (sizes 1..19) gives a bound below N/2 for every N from 33 to 400 except N=32; sizes 20..24 and 32 are not covered by the 17-19 blocks alone (the pack's separate 20..26 certificates cover most of them).", "error", "open: correct the stated excess (3/2 at r=5) and replace the 3-block argument by the partition table")
add(WP + " abstract, 1, App Q", GR, "Pure linear round two U(N) < N/2 exactly for N>=17; limiting density <= 123372457/260000000 = 0.47450945 (26-site dual, 1,023 multipliers); Grok 23-site dual gives <= 109452849/230000000 < 0.47588196; earlier 20-site 0.4792844.",
    "BOUND|k=3|SA-round2-limit|AtlasWP2026-Grok|<=123372457/260000000", "partly", "none in 93", V3 + " relaxation_arithmetic and d2pw v2: 123372457/260000000 = 9490189/20000000 = 0.47450945; 0.47588195 < 0.47588196; 1198211/2500000 = 0.4792844. Certificates not re-verified.", "", "open: sandbox run of the Grok verifier or an independent exact-rational dual check")
add(WP + " 1, App M, App Q", AS, "Degree-four Boolean moment (PSD) model: strict crossing below half from N=17; limiting density <= 46363623121702599/115000000000000000 < 0.403162 (23-site Gram certificate); table 17: 0.470673, 19: 0.434860, 23: 0.403162.",
    "BOUND|k=3|Lasserre-deg4|AtlasWP2026-AstraLasserre2|limit<=0.403162", "partly", "E142-C-1353", "Arithmetic: value 0.40316194 < 0.403162. Gram certificates not re-verified. Pack warns that upper bounds of different models cannot be ordered.", "", "open: rerun lab/astra_lasserre2/check.py in a sandbox")

# ---------------- V. ratio question ----------------
add(WP + " App L", GLM, "For every fixed m>=65, r_3(N)/r_m(N) -> 0 (Raghavan + Rankin/O'Bryant); hence some fixed j in {3..64} has liminf r_j/r_{j+1} = 0; thresholds m>=513 (BS 1/9), m>=4097 (KM 1/12).",
    "BOUND|k=*|ratio-liminf-zero|AtlasWP2026-AppL|some j<=64 with liminf r_j/r_{j+1}=0 (conditional on Raghavan)", "agree", "E142-C-1675",
    "Pigeonhole re-derived; thresholds m = 65, 513, 4097 recomputed from ceil(log2 m) > 6, 9, 12 (ratio_thresholds_m). Conditional on an unrefereed preprint; label 'derived' is right.", "", "adopted")
add(WP + " 1, App L, App U", NE, "Positive-density form: for every eps>0 some fixed j in {3..64} has upper density >= 1/62 in {N : r_j/r_{j+1} <= eps}; one index works at every threshold; with KM and O'Bryant: j<=4096, density >= 1/4094, bound exp(-d (log N)^(1/12)).",
    "BOUND|k=*|ratio-upper-density|AtlasWP2026-Neon-RATIO|j<=64 density>=1/62; unconditional-input form j<=4096 density>=1/4094", "new-to-us", "none in 93; E142-C-1675",
    "Factor counts 62 and 4094 re-counted; the covering argument and the nested level-set step reviewed and sound. Elementary pigeonhole, so priority is probably folklore (pack says so for the shape). Lean derivation not rerun.", "", "adopted")
add(WP + " App L 'The crossover is astronomical'", GLM, "With c=C=1, E(N) = -(log N/log log N)^(1/6) + (log N)^(1/7) is positive for 26<N<exp(2.0995e9) and E(10^200)=+0.347.",
    "COMPUTE|k=3|appL-crossover|AtlasWP2026|E>0 for 26<N<exp(2.0995e9)", "agree", "none in 93", V3 + " appL_exponent: smallest N with E>0 is 27; bisection crossover log N = 2.0994671586e9; E(10^200)=0.347 (numerical_approximation).", "", "adopted")

# ---------------- VI. counting / entropy ----------------
add(WP + " 3.5, 7.2, App Q", NE, "Independence-polynomial coefficients c_j(N) fail log-concavity at (N,j)=(58,18), (59,18), (63,19), (64,19), (65,19), readable from OEIS A334187 (rows to N=70).",
    "VALUE|k=3|log-concavity-failures|OEIS-A334187+AtlasWP2026|(58,18),(59,18),(63,19),(64,19),(65,19)", "agree", "E142-C-0378", V2 + " arithmetic: all-index scan of the 957 b-file entries gives exactly those five failures; top-three tables for N=58,59,63,64,65 and Neon ratios 0.3919/0.4799/0.7323 reproduced.", "", "adopted")
add(WP + " 3.5, App Q, App U Table 6", NE, "At N=74 the top coefficients 79,166, 278, 1 violate log-concavity by 1,882; top three coefficients tabulated through N=92 (rows 87-92 single-source).",
    "VALUE|k=3|log-concavity-N74|AtlasWP2026|278^2=77284 < 79166*1; failure by 1882", "partly", "none in 93", "Arithmetic reproduced (lc_74 = 77284, 79166, 1882). N=74 lies beyond the OEIS triangle (n<=70) so the counts themselves are not recomputed; rows 70-86 two programs, 87-92 one deposit (the pack says so).", "", "open: independent count at N=74 (top-three coefficients)")
add(WP + " Appendix I, App Q", GLM, "I_3(60)=14,052,658,778; log2 I_3(60)/r_3(60)=1.774; entropy exact to N=60.",
    "VALUE|k=3|I3(60)|OEIS-A334187-rowsum|14052658778", "agree", "E142-C-0378", V2 + " arithmetic: row sum of A334187 N=60 is 14,052,658,778; ratio 1.774 (numerical_approximation).", "", "adopted")

# ---------------- VII. groups and geometry (variants) ----------------
add(WP + " 5.4, App P, App U (Prop 5.21)", MC, "Heisenberg H_4 (order 64), 4 distinct terms: 3,584 directed tuples, 1,792 up to reversal, 832 supports (96 inside each parity half, 640 crossing); H_5: 15,500 / 7,750 / 3,875; maximum 32 for H_4.",
    "COMPUTE|k=4|H4-supports|MCode-COMB041+AtlasWP2026|3584/1792/832", "agree", "none in 93", V2 + " groups_counts: H_4 and H_5 counts, 96/96/640 split and the 32-point witness avoiding all 832 supports reproduced. The maximum 32 (upper bound via 212,992 size-17 even-half subsets) is not recomputed.", "", "adopted")
add(WP + " 5.4, App P, App U", GR, "(Z/4)^3 four-term maximum 36 (Elsholtz-Pach); (Z/8)^2 maximum 28 (1,632 supports; 28-witness, 29 excluded); Heisenberg 32; density gap 1/16.",
    "VALUE|k=4|order-64-groups|ElsholtzPach2020+AtlasWP2026|36 (Z4^3); 32 (H4); 28 (Z8^2)", "partly", "none in 93", V2 + ": (Z/4)^3 has 448 supports and a 36-point witness free of all; (Z/8)^2 has 1,632 supports; 36/64-32/64=1/16. The exact maxima 36 and 28 were not recomputed.", "", "adopted")
add(WP + " App U (COMB-043), App D", MC, "H_4 five distinct terms: maximum 48 (16 increments of order 8, 1,024 ordered progressions, 512 supports, eight 8-cycles each keeping at most 6); abelian control 64.",
    "VALUE|k=5|H4-five-term-max|MCode-COMB043+AtlasWP2026|48; additive control 64", "agree", "none in 93", V2 + " groups_counts H4_k5: 1,024 directed / 512 supports, 48-point witness free, cycle bound 8*6=48 (best per 8-cycle without five consecutive = 6). Exact value 48 therefore proved by our own re-derivation.", "", "adopted")
add(WP + " App P, App U, App D", AS, "Odd modulus m: the substitution (x,y,z) -> (x,y,z-xy/2) maps right-power progressions of the Heisenberg group onto ordinary affine progressions; extremal values equal at every odd m.",
    "FORMAL|k=*|heisenberg-odd-modulus-isomorphism|AtlasWP2026-AstraHeisenberg|H_m power-line hypergraph ~ AG progressions for odd m", "partly", "none in 93", "Algebra read (quadratic terms cancel, bijection on slopes); seven Lean declarations claimed (axioms propext, Quot.sound only) not rerun.", "", "open: Lean replay by the formal reader")
add(WP + " App P, App U, local-density 7", AS, "H_5 four-term: maximum in [42,44] (Edel-Landjev Thm 7: projective cap 44, removing a 2-point plane gives 42); elementary upper bound 49 by plane counting; atlas 42-set cannot be extended by a projective point, unlike the 14 sections of the two printed examples.",
    "BOUND|k=4|H5-affine-cap|EdelLandjev2010+AtlasWP2026|42<=M<=44 (49 elementary)", "agree", "none in 93",
    V2 + " pg35: PG(3,5) has 156 points and 806 lines; both printed caps have size 44, at most 3 per line, 8 and 6 plane sections of size 2; atlas 42-set: all 114 outside points lie on a 3-secant; plane identity sum (X-6)(X-11) = 130 > 0 gives the 49 bound.", "", "adopted")
add(WP + " App U (COMB-044)", AS, "Cyclic coset counts do not detect progressions: in Z/7 the sets {0,1,3} and {0,1,2} pass the same counts (c_3(7)=3); in H_4 the set {1,d,...,d^(k-1)} passes all 640 cyclic cosets for k=4,5.",
    "FORMAL|k=*|coset-count-counterexample|AtlasWP2026-AstraCosets|converse of coset test fails", "partly", "none in 93", "c_3(7)=3 recomputed (cyc_cap.py). The 640-coset statement and the Lean proofs not rerun.", "", "adopted")
add(WP + " App Q, App U (COMB-042)", MC, "Step-40 Hadamard walk with phase defects on a maximum 3-AP-free subset of [1,40]: 20 supports, return probability 61024094993/137438953472 (denominator 2^37) attained only by the Cantor pattern; second-moment rank 13th, participation rank 16th.",
    "COMPUTE|k=3|COMB-042-walk|MCode-COMB042+AtlasWP2026-replay|return 61024094993/2^37 unique max", "unverifiable", "none in 93", "Denominator 2^37 and value 0.444009 checked; the walk itself was not rerun (variant of a quantum-walk application, not #142).", "", "open: independent implementation by another reader")

# ---------------- VIII. packing / saturation / games ----------------
add(WP + " 1, App O, App P, App U", AS, "Complement triples: at N=7 the ten maximum sets have 0 or 1 triple in the complement; N=39: 307 maximizers, 102..118; N=40: 20 maximizers, 110..113; identity T(A^c)=T-sum d(v)+sum d(u,v), codegree <= 3.",
    "VALUE|k=3|complement-triples|AtlasWP2026-ACMP1|N=7: 0-1 (10 sets); N=39: 102-118 (307); N=40: 110-113 (20)", "new-to-us", "none in 93", V2 + " orbits27_complement: exact branch-and-bound reproduces all three rows (10/0-1, 307/102-118, 20/110-113).", "", "adopted")
add(WP + " App U, App P", AS, "Maker-Breaker on [N] with 3-APs: Maker wins moving first iff N>=5 and moving second iff N>=10.",
    "K:E142-C-0400", "agree", "E142-C-0400", V3 + " maker_breaker: exact minimax N=3..11 gives thresholds 5 (first) and 10 (second), monotone afterwards.", "", "adopted")
add(WP + " App Q, App P", AS, "Disjoint colours: given a maximum set of size R=r_k(N) there is a disjoint k-AP-free set of size >= R-2 r_k(R); m disjoint classes cover (m-o(1))R points (derived; 3,667 finite checks).",
    "BOUND|k=*|disjoint-packing|AtlasWP2026-AstraPacking|second class >= R-2 r_k(R)", "partly", "none in 93", "Averaging argument read and plausible; the 3,667 finite checks were not rerun.", "", "open: reader of seats/astra-disjoint-packing.md")
add(WP + " App Q, App P, App S", AS, "Saturation: for 3-APs the all-length sqrt order of the minimum complete (maximal) set follows from Csajbok-Nagy (arXiv 2401.06283); earlier 'original solution' wording retracted.",
    "K:E142-C-0093", "agree", "E142-C-0093; E142-C-0819", "Pack now cites prior art. Own check of their interval consequence (Lemma 3.3 of arXiv 2606.30186, read today): for every N in 41..1499 an inclusion-maximal 3-AP-free subset of an interval of length N with at most 2 sqrt(N) elements exists (max ratio 1.999); csajbok_nagy_interval true.", "", "adopted")
add(WP + " App Q, App U", AS, "k=4, N=28: minimum saturated size 11 (218 minimizers), maximum 17 (4 maximizers); for k>=4 any maximal set satisfies N <= s(s-1)+1 for odd s.",
    "VALUE|k=4|saturation-N28|AtlasWP2026-AstraSat4|min saturated 11 (218), max 17 (4)", "partly", "E142-C-0752", "r_4(28)=17 from A003003; the 218 and 4 counts and the parity bound were not recomputed.", "", "open: small exhaustive recount")
add(WP + " 8.1", GLM, "Saturation: every outside point is a completion of a pair inside; each pair has at most k-1 completions, so N-s <= (k-1) C(s,2) and s >= c sqrt(N).",
    "BOUND|k=*|saturation-pair-completions|AtlasWP2026-S8.1|each pair <= k-1 completions", "disagree", "none in 93",
    V3 + " sec8_pair_completions: for k=3 a pair (a,b) has up to 3 completions (2a-b, (a+b)/2, 2b-a), e.g. (3,5), not k-1=2; App O of the same pack says codegree at most three. Conclusion s >= c sqrt(N) is unaffected (constant changes).", "error", "open: replace k-1 by C(k,2)(k-2) (3 for k=3)")

# ---------------- IX. Lean / formal / SAT ----------------
add(WP + " 10.1, App D 2", OP, "Upstream erdos_142 closes with answer := r k by IsEquivalent.refl; lacks 3<=k; k=0,1,2 degenerate.",
    "K:E142-C-0673", "agree", "E142-C-0636; E142-C-0637; E142-C-0673", "Same vacuity reading as our ledger; pinned upstream commit b33be91 (ours d0fda09 / c55b4a3).", "", "adopted")
add(WP + " App D 7", OP, "'The vacuity proof is checked by reading; the Lean file is in opus-dossier/lean/', yet Appendix D tabulates kernel-checked theorems elsewhere.",
    "FORMAL|k=*|vacuity-proof-status|AtlasWP2026-AppD7|checked by reading (not kernel run?)", "partly", "E142-C-0673; E142-C-0636", "The three theorems are one-line terms and are certainly accepted by Lean; the sentence is inconsistent with the 'proof-checked' vocabulary used elsewhere in the pack.", "issue", "open: state the Lean version and the exact build command, or relabel")
add(WP + " App D 8, App U 'What the unrestricted maximum counts'", AS, "Patched Lean model: r_pos, candidate_eventually_pos, interval maximum for every k>=1 and N; erdos_142_patched keeps one admission (sorryAx); auxiliary lemmas use standard axioms only.",
    "FORMAL|k=*|patched-statement-lemmas|AtlasWP2026-P10|r_pos; candidate_eventually_pos; r_is_interval_maximum", "unverifiable", "none in 93", "No Lean run (read-only scope, no toolchain). Axiom outputs are linked (lab/out/lean_axioms.log).", "", "open: Lean reader")
add(WP + " App D (rothNumberNat note), App U", AS, "At every length including zero, formal-conjectures three-term maxCard equals Mathlib rothNumberNat (Lean).",
    "K:E142-C-0594", "partly", "E142-C-0594", "Our ledger had this as 'derived'; the pack claims a kernel-checked equality (docs/research/HISTORICAL_REPLAY.md). Would upgrade our label if replayed.", "", "open: Lean reader")
add(WP + " 10.4", GLM, "Lean fence audit: 33 files scanned; proved tier 22 files, 193 theorems, 0 sorries; fenced tier 7 files with 22 sorries; 0 axioms/admit/native_decide.",
    "FORMAL|k=*|lean-fence-audit|AtlasWP2026-S10.4|33 files = 22 proved + 7 fenced (+4 unaccounted)", "unverifiable", "none in 93", "22+7 = 29, not 33: four files are not placed in either tier by the sentence. Counts not rerun.", "issue", "open: state the tier of the remaining four files")
add(WP + " App S, App U (SAT receipts)", GR, "Archived witnesses cover 326 known r_k(N) values (k=3..6 to N=77,67,102,80); 312 UNSAT proofs reconstructed by Astra and accepted by drat-trim (296 with 66,721,254 proof lines, 16 by unit propagation); cake_lpr LRAT replay of all 312 at aad99fa.",
    "COMPUTE|k=3,4,5,6|SAT-receipts|AtlasWP2026-GrokSAT|326 witnesses; 312 proofs", "unverifiable", "E142-C-0795 (different audit)", "Arithmetic re-added: 77+67+102+80=326; per-k counts 75+64+98+75=312; 326-312=14 = 2+3+4+5 thresholds exceeding N. Proofs not rerun (large traces).", "", "open: sandbox spot-check of three small cases")
add(WP + " App D, App U", AS, "Lean proofs of cutoff results are conditional: each states 'if the finite certificate inequality holds then beta = p/q' (CutoffWindow, Cutoff23Plateau, Period78, CyclicDensity); the finite certificate is discharged by C++/Python.",
    "FORMAL|k=*|lean-conditional-cutoff-theorems|AtlasWP2026-AppD|Lean proves implication from certificate, not the certificate", "agree", "E142-C-1634",
    "Pack states this precisely (App D, App U 'Which statements Lean proves'); the title phrase 'machine-checked proofs' (subtitle) over-reads it.", "concern", "adopted")

# ---------------- X. provenance, authorship, licence, integrity ----------------
add("white-paper/NOTICE, README.md, " + WP + " header", OWN, "Original material Apache-2.0; OEIS data and adaptations CC BY-SA 4.0; relicensed from MIT (+CC-BY-4.0 text) at v0.4.0.",
    "META|k=-|licence|AtlasPack0.5.0|Apache-2.0 for original material; CC BY-SA 4.0 for OEIS data", "agree", "E142-G-0049; E142-G-0575; E142-G-0461",
    "OEIS licence stated correctly (CC BY-SA 4.0, EULA link); no 'CC-BY-NC' string remains in the three papers (grep). Relicensing of multi-contributor AI-drafted text by one owner not verifiable here.", "dilemma", "adopted")
add("white-paper/HARDENING_LOG.md, " + WP + " header", OWN, "AI disclosure: 'GLM 5.3 Abliterated Max drafted the text, tables and computations under the owner's direction; the cited seats contributed reports' vs header 'OpenCode Go, Astra, Fable/Opus, Neon, MiniMax and Grok contributed drafts, computations or reviews'.",
    "META|k=-|ai-disclosure|AtlasPack0.5.0|GLM drafted vs six lanes contributed", "partly", "E142-G-0363; E142-G-0055",
    "Two public statements of who produced the text disagree; no exact model IDs or versions are given for any lane; the author line names one human.", "issue", "open: single disclosure paragraph with model IDs per lane")
add(WP + " App S, App P, App U", OP, "'Claude Opus 5.5 via Antigravity' (FO-prefixed seat report) is distinguished from the Fable 5.2 record; App P writes 'Opus/Fable's literature and statement-fidelity work'; App U lists 'Antigravity / Neon' for Neon.",
    "META|k=-|claude-lane-attribution|AtlasPack0.5.0|Opus 5.5 vs Fable 5.2; Antigravity label reused for Neon", "partly", "E142-G-0414; E142-G-0363",
    "The same label (Antigravity) names the host of two different model families; 'Opus/Fable' merges two lanes. The pack does not cite our dossier or site at all (grep: no research_notes, no github.io).", "issue", "open: one label per lane; cite the Erdos #142 Research Dossier by its public name if cited")
add(AA + " section 6", AS, "Reviews 'the separately reconciled Opus research dossier' and links reports/Erdos 142 Opus research dossier.md.",
    "META|k=-|dossier-branding-in-astra-paper|AstraAuditPaper|calls the reconciled report an 'Opus research dossier'", "partly", "none in 94; owner request that the dossier carries a collective public name",
    "Our report is the collective 'Erdos #142 Research Dossier' (first edition written by Fable sessions, delta by Opus/Sonnet); calling it Opus's work conflates it with the opus-dossier/ lane. The link target path itself still contains 'Opus'.", "issue", "open: owner decision on renaming reports/ file and fixing the sentence")
add("white-paper/MANIFEST.sha256, INDEX.md, ERDOS_142_ATLAS.zip", OWN, "Pack integrity: manifest hashes for 18 files; INDEX table first-16 digests; the ZIP members equal the files.",
    "COMPUTE|k=-|pack-integrity|AtlasPack0.5.0|MANIFEST, INDEX digests, ZIP members consistent", "agree", "E142-G-0446 (a different manifest)", V3 + " integrity: every manifest line matches the blob at CUT, all INDEX digests and sizes match, all 17 ZIP members are byte-identical to the files; same for papers/local-density (MANIFEST 11, RELEASE_MANIFEST 17, ZIP 12).", "", "adopted")
add(WP + ", " + LD + ", " + AA, OWN, "All pinned GitHub links point at objects in the repository (blob/tree at fixed revisions).",
    "COMPUTE|k=-|pinned-link-audit|AtlasPack0.5.0|255 distinct pinned links resolve", "agree", "none in 93", V3 + " pinned_link_audit: 255 distinct (revision,path) pairs from 421 link occurrences all exist in local history; one relative link of the Astra paper (../../grok-dossier/WHITE_PAPER.pdf) is broken at CUT (30 of 31 resolve).", "issue", "adopted")
add("white-paper/INDEX.md, " + WP + " header", OWN, "Pack 0.5.0 reports 552 findings and 126 bounds at research revision 7ed9318.",
    "META|k=-|register-counts|AtlasPack0.5.0|552 findings; 126 bounds at 7ed9318", "agree", "none in 93", "git: FINDINGS.tsv at 7ed9318 has 552 data rows, BOUND_ZOO.csv 126; at CUT FINDINGS.tsv has 553 (pack built before the last row). Register class vocabulary conforms (ten classes, nine labels) in all 553 rows.", "", "adopted")
add(WP + " 12, App D 3", GLM, "Prose register summary and formalisation table use classes outside the ten-class rule: B26 [error] but D02 [weird], D04 [insight], N01 [no-go], M01 [myth]; App D rows F02 'specification', F03 'proved', F07 'convention'.",
    "META|k=-|class-vocabulary-in-prose|AtlasWP2026|non-conforming finding classes in prose", "disagree", "none in 93", "AGENTS rule 3 allows exactly ten classes; the register file conforms, the paper prose does not.", "issue", "open: map each prose label to one of the ten classes")
add(WP + " 5.2", GLM, "Constants table row 'Lower bound on c_3 | - | >= ?'.",
    "META|k=3|placeholder-row|AtlasWP2026-S5.2|unfinished table row", "disagree", "none in 93", "Placeholder text ships in the public paper.", "issue", "open: delete the row or fill it")
add(WP + " 11, 12", GLM, "'The full register is FINDINGS.tsv (100+ rows)'; 'the 60 portals in PORTALS.csv'; '80-lens index' while the same pack reports 552 findings and AGENTS records 88 portals.",
    "META|k=-|stale-register-sizes|AtlasWP2026-S11-12|100+ rows; 60 portals", "disagree", "none in 93", "Stale counts inside the 0.5.0 edition (the new header says 552 findings).", "issue", "open: generate these counts")

# ---------------- XI. local-density paper ----------------
add(LD + " 1", OWN, "Author block names the owner, an ORCID, a city and 'independent researcher'; no statement that the text was AI-drafted or that it is not peer reviewed (first edition credits MCode with drafting).",
    "META|k=-|authorship-and-privacy|LocalDensity2.1|owner identifiers in public front matter; no AI-assisted banner", "partly", "E142-G-0680; E142-G-0363",
    "Personal data in a public repository is already our G-0680; the paper also lacks the 'AI-assisted working document, not peer-reviewed' notice the owner's playbook requires.", "concern", "open: owner decision")
add(LD + " 2", MC, "Theorem: for finite D, f_{k,D}(N)/N converges to a rational beta_k(D) attained by a periodic set (finite-state, max cycle mean); finite correction r_k(N) <= f_{k,D}(N) <= (N+D) beta_k(D); 'N instead of N+D' fails at k=3, D=1, N=1.",
    "BOUND|k=*|finite-correction|LocalDensity2.1|r_k(N)<=f_{k,D}(N)<=(N+D)beta_k(D)", "agree", "E142-C-1181; E142-C-1675", "Proof re-read: path/cycle decomposition and padding by D zeros are sound; counterexample f_{3,1}(1)=1 > 2/3 checked by hand.", "", "adopted")
add(LD + " 2", MC, "For every fixed alpha>0, D^alpha beta_3(D) -> infinity, since beta_3(D) >= r_3(2D+1)/(3D+1) and exp(-C sqrt(log D)) decays slower than any power; so no fixed-exponent power law fits the ladder.",
    "BOUND|k=3|no-power-law-beta3|LocalDensity2.1|D^alpha beta_3(D) -> infinity for every alpha>0", "agree", "none in 93", "Derivation re-done from the padding bound and Behrend/EHPS; consistent with the pack's App P statement log(1/beta_3(D))/log D -> 0.", "", "adopted")
add(LD + " 3", AS, "Local table: beta_3(D) exact for 1<=D<=51 (3/13 on 39..51); D=52 first undetermined, 14/65 <= beta_3 <= 11/48 through 64.",
    "K:E142-C-0465", "agree", "E142-C-0465", "Same ladder as the atlas; see the D=27..39 rows above for our recomputation.", "", "adopted")
add(LD + " 3 (four-term paragraph), INDEX.md", NE, "Four-term: exact through D=21; at D=22 'a period-27 word attains 11/27 while the 7/16 upper run gives 11/27 <= beta_4(22) <= 7/16, exact value undetermined'.",
    "DENSITY|k=4|beta_4(D=22) bracket|LocalDensity2.1|11/27<=beta_4(22)<=7/16", "disagree", "E142-X-536 (neighbouring conflict)", "Superseded the same day by the atlas pack (exact 16/39, plateau 11/27 on 23..26, five-term plateau); two public documents of the same repository now state different facts.", "error", "open: refresh edition 2.1 or mark it as a dated snapshot")
add(LD + " 7", MC, "Spin-1 coupling check: Clebsch-Gordan coefficients for the ordered input pairs (++,+-,-+,--) equal 1, 0.7071067811865475, 0.7071067811865475, 1; the contracted rotation Gram matrix is 2I (replayed 1.999999897140 on a 4,000-node grid).",
    "COMPUTE|k=-|libirrep-spin-check|LocalDensity2.1-COMB041|CG 1, 1/sqrt2, 1/sqrt2, 1; Gram 2I", "unverifiable", "none in 93", "Values are the coupling of two spin-1/2 inputs, but the text calls them 'spin-1 coupling coefficients' (wording ambiguity). Not rerun; unrelated to #142 mathematics.", "issue", "open: wording fix")
add(LD + " 7 (order-five quotient)", AS, "H_5: 42<=M<=44 and elementary 49 (sum (X-6)(X-11)=130); atlas 42-set inequivalent to the 14 sections of the two printed 44-caps.",
    "BOUND|k=4|H5-affine-cap|EdelLandjev2010+AtlasWP2026|42<=M<=44 (49 elementary)", "agree", "none in 93", "Same facts as the atlas, recomputed (pg35).", "", "adopted")
add(LD + " 5", AS, "Endpoint parity: r_k(2k-1)=2k-2 for odd k and 2k-3 for even k (two deletions, k and 1).",
    "VALUE|k=*|endpoint-parity|LocalDensity2.1|r_k(2k-1)=2k-2 (k odd), 2k-3 (k even)", "agree", "none in 93", V2 + " opposite_regime: matches for k=3..8.", "", "adopted")

# ---------------- XII. Astra audit paper ----------------
add(AA + " intro, 1, 2", AS, "beta_3(D)=8/27 for 19<=D<=26 (h-potential: 27 O <= 8 N + 104 on a 14,273,328-vertex, 19,925,242-edge graph); 81 maximizing periodic orbits, all simple 27-cycles; 3^(1+2+4)=2187 eight-sets.",
    "K:E142-C-0458", "agree", "E142-C-0458; E142-C-0003", V2 + " Z27: 2187 cyclically 3-AP-free 8-sets in Z/27, 81 rotation classes, none with 9 points; the intercept 104 for slope 8/27 at D=19 matches our ledger (C-0003: (8L+104)/27).", "", "adopted")
add(AA + " intro, 3", AS, "'With every step through 27 forbidden the certified interval is 2/7 <= beta_3([27]) <= 384/1321' (width 46/9247); scalar relaxation optimum 25/86 exceeds it by 1/113606.",
    "DENSITY|k=3|beta_3(27) bracket|AstraAuditPaper|2/7<=beta_3([27])<=384/1321", "disagree", "E142-C-0462; E142-X-536",
    "Arithmetic correct (46/9247, 1/113606) but the status is stale: the atlas pack proves beta_3(27)=2/7 exactly (own recomputation: 7 f_27(n)<=2n+30). The audit paper (30 Nov) was not updated.", "error", "open: add an erratum or update the paper")
add(AA + " 1-2", AS, "Stability: every maximizing shift-invariant law is a mixture of the 81 cycle laws; an aperiodic word keeps positive density distance 7/27 from every periodic maximizer (|P triangle Q| = 14).",
    "CONSTRUCT|k=3|beta_3(19..26)-aperiodic-maximizer|AstraAuditPaper|disagreement fraction >= 7/27", "agree", "none in 93", V2 + ": |P delta Q| = 14 for the two displayed 8-sets (P_Q_same_rotation_class false, sym_diff 14), 14/54 = 7/27.", "", "adopted")
add(AA + " 3", AS, "Scalar run-count LP: inequalities 27 O - 8N + M27 <= 112 (limit 16/55) and 168 O - 50 N + 7 M27 + M21 <= 786 (limit 25/86); mixture of cycles of periods 27, 21, 28 with multiplicities 3, 3, 1 (lengths 172, occupied 50) saturates all lag inequalities; local test 3873 alpha + ... <= 1152 gives 384/1321.",
    "BOUND|k=3|beta_3([27])-scalar-and-local|AstraAuditPaper|16/55; 25/86; 384/1321", "partly", "E142-C-0462", "Arithmetic reproduced (16/55, 25/86, 3963 alpha <= 1152, 172 = 3*27+3*21+28, 50 = 24+18+8); the all-edge potentials were not recomputed. Superseded by the exact 2/7.", "", "adopted")
add(AA + " 4", AS, "Sparse differences: r_k(s)/(4s-2) <= gamma_k(s) <= beta_k([s]) <= r_k(s)/s; two prescribed steps: worst pair is a dilation of {1,3} with density 4/7.",
    "BOUND|k=*|sparse-difference-sandwich|AstraAuditPaper|r_k(s)/(4s-2)<=gamma_k(s)<=beta_k([s])<=r_k(s)/s", "partly", "none in 93", "d2pw v4: the exact maximum for steps {1,3} equals ceil(4n/7) except 4 at n=5 for all n<=40 (dynamic programming). The (4s-2) lower bound proof was read, not recomputed.", "", "adopted")
add(AA + " 4", AS, "Iterated limits: lim_k lim_N r_k(N)/N = 0 but lim_N lim_k = 1; a nondecreasing schedule k(N)=o(log N) has the whole of [0,1] as subsequential limits (priority: Brown-Freedman 1989 for part of it).",
    "BOUND|k=*|iterated-density-limits|AstraAuditPaper-ADL|0 vs 1; schedule with all limit points", "agree", "E142-C-0215", "Standard for the two orders; the schedule construction read, not recomputed; prior art cited.", "", "adopted")
add(AA + " 5", AS, "Raghavan v3 Theorem 1.4 as stated gives G_3 >= c (log N/log log N)^(1/6); a criticism of the printed auxiliary Theorem 4.9 appears in the Kiral manuscript and Grok's audit; Kiral's improvement awaits adjudication.",
    "K:E142-C-0027", "agree", "E142-G-0013; E142-G-0001; E142-G-0100", "Matches our own finding that Thm 4.9 and Lemma 4.4 are wrong as printed (XOO R2-R02/R03); the window uses Thm 1.4 as stated.", "", "adopted")
add(AA + " header, 6", AS, "'This is an AI-generated working paper in the owner's shared research repository'; credits only 'Codex/Astra'; no model ID.",
    "META|k=-|ai-disclosure|AstraAuditPaper|AI-generated working paper, no model ID", "agree", "E142-G-1733", "Honest disclosure, but no exact model ID or version (our G-1733 pattern); no banner string in the owner's required wording.", "issue", "adopted")

# ---------------- XIII. Part I miscellany ----------------
add(WP + " 6.1-6.3", GLM, "Local-maximum game: in 9 of 50 exhaustive cases every optimal left half rules out a global optimum; ternary C_t is saturated with 2^t points on scale 3^t (density N^(-0.369)).",
    "VALUE|k=3|local-maximum-game|AtlasWP2026|9 of 50 exhaustive cases", "partly", "E142-C-1617", "The ternary-digit argument (carry-free 3-AP-freeness and saturation) re-derived and correct; the 9/50 table was not recomputed here.", "", "adopted")
add(WP + " 7.2", GLM, "Salem-Spencer-type normalized counting function has limit-point set [1, 2^(log_3 2)] = [1, 1.5486]; no constant C with count(N) ~ C N^alpha.",
    "VALUE|k=-|salem-spencer-limit-set|AtlasWP2026-Grok-G5|[1,1.548563]", "agree", "none in 93", "2^(log_3 2)=1.5486 and 2^(1-alpha)=1.2915 recomputed by hand from alpha=0.63093.", "", "adopted")
add(WP + " 9", GLM, "No-go countermodel U(n)=ceil(n exp(-Phi(log n))) satisfies monotonicity, subadditivity, almost multiplicativity and the leading deficit yet has sporadic losses at exp(2^i).",
    "HYP|k=*|no-go-countermodel|AtlasWP2026-RESEARCH_ROUTES|elementary properties do not force an asymptotic", "unverifiable", "E142-C-1553", "Prior-work construction (RESEARCH_ROUTES.md); not rederived here. Labelled a test of inference, not an extremal function.", "", "open: formalise the ramp counterexample")
