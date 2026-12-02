#!/usr/bin/env python3
"""Generate the canonical tables for the Erdős #142 atlas.

Run:  python scripts/gen_tables.py
Writes: BOUND_ZOO.csv, ZONES.csv, PORTALS.csv, FINDINGS.tsv, grok-dossier/OPEN_ISSUES_REGISTER.md, docs/ERRATA.md
"""
from __future__ import annotations

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# ---------------------------------------------------------------------------
# BOUND_ZOO
# ---------------------------------------------------------------------------
BOUNDS = [
    # id, object, bound, author_year, type, shape, label, source
    ("B001", "k=3", "r_3(N) <= N exp(-c (log N / log log N)^(1/6))", "Raghavan 2026", "upper", "stretched-exponential in log N / log log N", "reported", "arXiv 2603.27045v3 Thm 1.4"),
    ("B002", "k=3", "r_3(N) <= N exp(-c (log N)^(1/6))", "Kıral 2026", "upper", "claimed removal of log log loss", "unverified", "Zenodo 24643030"),
    ("B003", "k=3", "r_3(N) <= N exp(-c (log N)^(1/9))", "Bloom-Sisask 2023", "upper", "superseded by Raghavan", "verified", "arXiv 2309.02353"),
    ("B004", "k=3", "r_3(N) <= N exp(-c (log N)^(1/12))", "Kelley-Meka 2023", "upper", "first quasipolynomial", "verified", "arXiv 2302.05537"),
    ("B005", "k=3", "r_3(N) <= N / (log N)^(1+c)", "Bloom-Sisask 2020", "upper", "broke log barrier", "verified", "arXiv 2007.03528"),
    ("B006", "k=3", "r_3(N) <= N (log log N)^5 / log N [exponent on log log misprinted; superseded by B006R]", "Sanders 2011", "upper", "superseded by B006R: Sanders' bound has exponent 6 on log log", "reported", "Ann. Math. 174"),
    ("B007", "k=3", "r_3(N) = O(N / log log N)", "Roth 1953", "upper", "first nontrivial", "verified", "J. London Math. Soc. 28"),
    ("B008", "k=3", "r_3(N) >= N exp(-(2 sqrt(ln(24/7))+o(1)) sqrt(ln N))", "EHPS 2024", "lower", "EHPS construction, natural logs; superseded as best by ERB01/ERB02 (Elsholtz-Roth, arXiv:2611.40206v1, 2026-11-30, reported); row kept 2026-12-01 (Lane E, LE02)", "reported", "arXiv 2406.12290"),
    ("B009", "k=3", "r_3(N) >= N 2^(-(2 sqrt(log_2(24/7))+o(1)) sqrt(log_2 N))", "EHPS 2024", "lower", "base-2 form of B008; superseded as best by ERB01/ERB02 (Elsholtz-Roth, arXiv:2611.40206v1, 2026-11-30, reported); row kept 2026-12-01 (Lane E, LE02)", "reported", "arXiv 2406.12290"),
    ("B010", "k=3", "r_3(N) >= N 2^(-(2.828+o(1)) sqrt(log_2 N))", "Behrend 1946", "lower", "classical sphere", "verified", "PNAS 32"),
    ("B011", "k=4", "r_4(N) <= N / (log N)^c", "Green-Tao 2017", "upper", "some c>0", "verified", "Mathematika 63"),
    ("B012", "k>=5", "r_k(N) <= N / exp((log log N)^(c_k))", "Leng-Sah-Sawhney 2024", "upper", "c_k>0, not summable", "verified", "arXiv 2402.17995"),
    ("B013", "k>=3", "r_k(N) <= C_k N exp(-c_k (log N)^(eps_k))", "OpenAI 2026", "upper", "paper-only; all k", "paper-only", "OpenAI Math family 159"),
    ("B014", "k>=3", "r_k(N) <= C N exp(-c (log log N)^(1+eta))", "OpenAI 2026 Lean", "upper", "kernel-checked weaker bound", "proof-checked", "lean/OAI/.../Model.lean"),
    ("B015", "k>=3", "r_k(N) >= N exp(-C_k (log N)^(1/ceil(log2 k)))", "Rankin/O'Bryant/Hunter", "lower", "digital staircase", "reported", "Rankin 1961; O'Bryant 2011; Hunter 2024"),
    ("B016", "k=3", "r_3(211)=43", "OEIS A003002", "exact", "last tabulated", "verified", "OEIS b-file"),
    ("B017", "k=3", "r_3(212) in {43,44}", "Ergezer 2026", "exact-partial", "hard pocket", "reported", "arXiv 2606.04016"),
    ("B018", "k=4", "r_4(142)=58", "OEIS A003003", "exact", "last tabulated", "verified", "OEIS b-file"),
    ("B019", "k=5", "r_5(115)=67", "OEIS A003004", "exact", "last tabulated", "verified", "OEIS b-file"),
    ("B020", "k=6", "r_6(147)=95", "OEIS A003005", "exact", "last tabulated", "verified", "OEIS b-file"),
    ("B021", "k=3,D=12", "beta_3(12)=56/177", "Raff-Zeilberger; verified", "bounded-difference", "period 177", "verified", "finite_range.json"),
    ("B022", "k=3,D=13", "beta_3(13)=6/19", "Raff-Zeilberger; verified", "bounded-difference", "period 19", "verified", "finite_range.json"),
    ("B023", "k=3,D=19", "8/27 <= alpha_{3,19} <= 875/2774 < 6/19", "codex computation", "bounded-difference", "historical enclosure; ASB09 gives the exact value", "reported", "erdos142-codex-computation"),
    ("B024", "k=3", "G_3 = log(N/r_3); 1/6 <= liminf log G_3/loglog N <= limsup <= 1/2", "synthesis", "window", "defect exponent", "derived", "ATLAS section 1"),
    ("B025", "k=3", "r_3/r_4 at N=142 is 0.568965...", "opus lab", "finite ratio", "decreasing in N?", "computer-assisted", "lab_results.json E7"),
    ("B026", "k=4", "r_4/r_5 at N=115 is 0.746268...", "opus lab", "finite ratio", "decreasing in N?", "computer-assisted", "lab_results.json E7"),
    ("B027", "k=5", "r_5/r_6 at N=115 is 0.870129...", "opus lab", "finite ratio", "increasing in k at fixed N", "computer-assisted", "lab_results.json E7"),
    ("B028", "3 <= j <= 64", "There exists a fixed j in {3,...,64} with liminf_{N->infinity} r_j(N)/r_{j+1}(N) = 0", "FRONTIER", "derived", "subsequence conclusion with the index unspecified", "derived", "FRONTIER.md section 3"),
    ("B029", "#3, k=3", "A set of positive integers with divergent reciprocal sum contains a nontrivial 3-AP", "Bloom-Sisask 2020", "theorem", "consequence of r_3(N) << N/(log N)^(1+c) for some c>0", "verified", "arXiv:2007.03528"),
    ("B029H", "#3, fixed k>=4", "A set of positive integers with divergent reciprocal sum contains a k-AP of positive common difference for every fixed k>=4", "OpenAI 2026, family 159", "theorem", "upstream Lean reciprocal-sum conclusion using the weaker quantitative input B014; the stronger B013 bound is paper-only", "reported", "openai/math@adc7f124, lean/docs/159.md and lean/ComparatorChallenges/ErdosReciprocal.lean"),
    ("B030", "#140", "r_3(N) << N/(log N)^C for all C", "Kelley-Meka 2023", "theorem", "k=3", "verified", "erdosproblems.com/140"),
    ("B031", "#139", "r_k(N)=o(N)", "Szemerédi 1975", "theorem", "all fixed k", "verified", "Acta Arith. 27"),
    ("B032", "cap set F_3^n", "2.2^n <= r_3(F_3^n) <= 2.756^n [lower base stale; superseded by B032R]", "Edel; Ellenberg-Gijswijt", "bounds", "superseded by B032R: the lower base 2.2 is stale (Edel 2004 gives 2.2173)", "reported", "Annals 2017"),
    ("B033", "sum-free", "max = ceil(N/2)", "classical", "exact", "top half / odds", "verified", "folklore"),
    ("B034", "Sidon", "F_2(N) ~ sqrt(N)", "Erdős-Turán", "exact asymptotic", "constant 1", "verified", "classical"),
    ("B035", "R(3,k)", "R(3,k) ~ k^2/log k [the leading constant is not 1; superseded by B035R]", "Ajtai-Komlós-Szemerédi", "exact asymptotic", "superseded by B035R: the order k^2/log k is known but the constant is open", "reported", "classical"),
    ("B036", "no-three-in-line", "n <= max <= 2n", "classical", "bounds", "exact open", "verified", "classical"),
    ("B037", "distinct distances", "Omega(N/log N) <= D(N) <= O(N/sqrt(log N))", "Guth-Katz etc.", "bounds", "superseded by B037R: exponent 1 is settled in the plane; only the power of log N is open", "reported", "Annals 2015"),
    ("B038", "van der Waerden W(2,k)", "exponential bounds [the upper bound is not exponential; superseded by B038R]", "classical", "bounds", "superseded by B038R: the upper bound is tower-type, not exponential", "reported", "classical"),
    ("B039", "Hales-Jewett density", "solved (qualitative)", "Furstenberg-Katznelson 1991 (ergodic); Polymath 2012 (combinatorial)", "theorem", "superseded by B039R: the author and year fields were wrong", "verified", "J. Anal. Math. 57 (1991); Ann. Math. 175 (2012)"),
    ("B040", "Kakeya finite field", "solved over finite fields [the real case is solved in R^3 and open for n >= 4; superseded by B040R]", "Dvir 2009", "theorem", "superseded by B040R: the finite-field case is solved (Dvir 2009); the real case is solved in R^3 and open for n >= 4", "verified", "JAMS 2009"),
    ("B041", "Ruzsa translation-invariant", "generic power-law", "Ruzsa", "conjecture", "AP equation degenerate", "reported", "Ruzsa 1993"),
    ("B042", "order of magnitude", "unknown for any k", "open", "open", "fine log-power open", "verified", "erdosproblems.com/142"),
    ("B043", "k=3,D=14..18", "beta_3(14)=beta_3(15)=beta_3(16)=beta_3(17)=beta_3(18)=6/19", "canonical lab 2026-11-29/30", "bounded-difference", "new exact certificates; 6/19 plateau D=13..18; D=18 graph has 7,207,773 states = I_3(36)", "computer-assisted", "lab/out/beta3_D14..18.json"),
    ("B044", "k=3,D=19", "maximum density over words of period 1 through 68 is 8/27, attained at period 27", "cross_model_audit + period19.py", "bounded-difference", "period-bounded optimum; the period-27 witness gives the unrestricted lower bound 8/27", "computer-assisted", "erdos142-opus-computation/cross_model_audit/results_period_check_D19.json and period19.py"),
    ("B052", "k=3,D=19..26", "beta_3(D) = 8/27 exactly for 19 <= D <= 26", "Neon4 Rust solver + independent Rust verifier + C++ replay", "bounded-difference", "the 6/19 -> 8/27 drop at D=19 is 10/513 ~ 0.0195; C++ verifier 14,273,328 vertices, 19,925,242 edges, 129 rounds; period-27 word 000001011010001000010000011, first progression at step 27", "computer-assisted", "lab/neon_plateau_replay/README.md"),
    ("B045", "k=3", "I_3(N) exact to N=32; log2 I_3/r_3 in [1.60,1.78] at N=20..32", "canonical lab + Neon4", "entropy", "counting bridge data", "computer-assisted", "lab/out/entropy.json"),
    ("B046", "k=3", "|states(beta_3(D))| = I_3(2D) for D=1..16", "canonical lab (two implementations)", "identity", "state-space identity", "computer-assisted", "lab/out/results.json state_identity"),
    ("B047", "k=3", "r_3 exact to N=152 (C solver); max-set counts agree with OEIS A262347 through N=108", "opus track", "exact", "r_3(<=152) is below the OEIS A003002 bound 211, so it is not an extension; the counts agree with A262347 through 108, and A262347 already reaches 140, so they are not an extension either (E04)", "reported", "erdos142-opus-computation/results"),
    ("B050", "k=3", "r_3(N) >= N exp(-C sqrt(log N)) eventually, for every C > 2 sqrt(ln(250/73)) = 2.219010118...", "555tery (Lean, Cairn C-58); replayed by Astra", "lower", "improves EHPS 2.220039; exponent stays 1/2; kernel-checked [propext, Classical.choice, Quot.sound]; superseded as best by ERB01/ERB02 (Elsholtz-Roth, arXiv:2611.40206v1, 2026-11-30, reported); row kept 2026-12-01 (Lane E, LE02); the Elsholtz-Roth abstract compares with EHPS, not with this constant", "proof-checked", "seats/astra-constant-replay.md; github.com/555tery/quandle-orbit-series b5741cbf"),
    ("B049", "k=3", "r_3(N) / (C N/(log N)^A) -> 0 for fixed real A and C>0", "Raghavan 2026; Codex deduction", "deduction", "Raghavan supplies the bound; Lean checks the generic exclusion lemma", "derived", "arXiv 2603.27045v3 Thm 1.4; seats/astra-formula-audit.md"),
]

BOUNDS.extend([
    ("ASB01", "size s_N of a constant-factor three-term sparse core", "s_N >= exp(c_K (log N/log log N)^(1/3)) eventually for fixed K", "Codex atlas using Raghavan and Behrend", "lower", "uniform over the chosen lists of steps", "derived", "seats/astra-sparse-differences.md A2"),
    ("ASB02", "gamma_k(s), k>=3", "r_k(s)/(4s-2) <= gamma_k(s) <= r_k(s)/s", "Codex atlas 2026", "two-sided", "uniform in k and s", "derived", "seats/astra-sparse-differences.md A1"),
    ("ASB03", "gamma_k(2), prime k>=3", "(k-1)^2/(k^2-k+1), unique primitive pair {1,k}", "Codex atlas 2026", "exact", "minimum over arbitrary step magnitudes", "derived", "seats/astra-pair-formulas.md"),
    ("ASB04", "gamma_4(2)", "2/3, unique primitive pair {1,2}", "Codex atlas 2026", "exact", "composite length", "derived", "seats/astra-pair-formulas.md"),
    ("ASB05", "gamma_3(3)", "1/2, unique primitive triple {1,2,3}", "Codex atlas using Kravitz", "exact", "three-step minimax", "derived", "seats/astra-sparse-differences.md A4"),
    ("ASB06", "gamma_3(4)", "4/9, unique primitive quadruple {1,2,3,4} using Yi-Gill-Bu", "Codex atlas using Yi-Gill-Bu 2026", "exact", "depends on external spectrum classification", "paper-only", "seats/astra-sparse-differences.md A5"),
    ("ASB07", "gamma_3(5)", "1/3 <= gamma_3(5) <= 16/37", "Codex atlas 2026; five-speed runner bound", "two-sided", "unbounded step magnitudes", "derived", "seats/astra-sparse-differences.md A6"),
    ("ASB09", "beta_3([D]), 19<=D<=26", "8/27", "Neon 4, independently replayed in C++", "exact", "all sequences, length-three APs", "computer-assisted", "neon4-dossier/lab/results/beta_exact_rust.jsonl; lab/neon_plateau_replay/README.md"),
    ("ASBP2", "beta_3([19] union {21,27}); beta_3([27])", "both <= 25/86, and beta_3([27]) >= 2/7", "Codex atlas 2026", "two-sided", "two-gap potential; full-cutoff interval width 3/602", "computer-assisted", "lab/astra_phase_breaks/README.md"),
    ("ASBP1", "beta_3([19] union {27}); beta_3([27])", "both <= 16/55, and beta_3([27]) >= 2/7", "Codex atlas 2026", "two-sided", "weighted density certificate; no extra steps needed for the upper bound", "computer-assisted", "lab/astra_phase_breaks/README.md; lab/astra_step27_lower/README.md"),
    ("ASB10", "beta_3([27])", "beta_3([27]) = 2/7 exactly, with two maximizing period-28 orbits", "Astra 2026-12-01 (strict-prefix theorem; two independent checkers)", "exact", "all sequences; the 2/7 lower bound is attained and the strict-prefix upper bound closes the interval", "computer-assisted", "lab/astra_cyclic27/README.md; lab/astra_cyclic27/strict_prefix.py; lab/astra_cyclic27/orbits.py"),
    ("ASB11", "beta_3(28)", "8/29", "Astra 2026-12-01 (strict prefix)", "exact", "periodic witness 11000000000000000110110000110; 45,380 states, 45,380 inequalities", "computer-assisted", "lab/astra_prefix_crosscheck/README.md; receipt.tsv"),
    ("ASB12", "beta_3(29..36)", "10/37", "Astra 2026-12-01 (strict prefix)", "exact", "periodic witness of period 37; 84,848-84,914 states per cutoff", "computer-assisted", "lab/astra_prefix_crosscheck/README.md; receipt.tsv"),
    ("ASB13", "beta_3(37..38)", "10/39", "Astra 2026-12-01 (strict prefix)", "exact", "periodic witness of period 39; 426,213 states, 426,212 inequalities", "computer-assisted", "lab/astra_prefix_crosscheck/README.md; receipt.tsv"),
    ("RVB01", "beta_3(52..64)", "14/65 <= beta_3(D) <= 3/13 for 52 <= D <= 64", "Atlas review, 2026", "two-sided", "period-65 lower and monotone upper", "computer-assisted", "lab/atlas_review_20261130/verify_witnesses.py"),
    ("RVB02", "pure linear round-two limiting density", "lim U(N)/N <= 1198211/2500000 = 0.4792844", "Atlas review, 2026", "upper", "20-site exact dual and restriction", "computer-assisted", "lab/atlas_review_20261130/SA_BLOCKS.md"),
    ("AHB04", "Four distinct sites in a four-term progression of (Z/8Z)^2", "maximum 28 of 64", "Grok MILP and independent Atlas integer exhaustion 2026", "exact", "parity split excludes 29; explicit 28-site witness", "computer-assisted", "lab/astra_heisenberg/z8_square.md; grok-dossier/tsotchke-lab/results/py_group_4ap.out"),
    ("AGRB1", "Pure linear round-two Sherali-Adams on interval 3-APs", "U(n)<n/2 for every n>=17; limiting density <=109452849/230000000", "Grok and atlas block certificates 2026", "upper", "rational dual at 23 and block subadditivity", "computer-assisted", "grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N23.json; lab/atlas_review_20261130/SA_BLOCKS.md"),
    ("AHB03", "H_5, four distinct sites on right progressions", "42 <= maximum <= 44", "Edel and Landjev 2010, affine restriction and odd-coordinate transfer", "two-sided", "projective maximum 44 and exhibited planes with two selected points", "derived", "doi:10.1007/s10623-010-9398-4, Theorem 7 and spectra; lab/astra_heisenberg/five.md"),
    ("AHB02", "H_5, equivalent to affine (Z/5Z)^3 for right powers", "42 <= maximum <= 49", "Atlas 2026", "two-sided", "42-site witness and plane-incidence upper bound", "computer-assisted", "lab/astra_heisenberg/five.md"),
    ("K5B25", "beta_5(25)", "5/9 <= beta_5(25) <= 5/8 < 16/25", "Atlas strict-prefix enumeration and period-27 witness", "two-sided", "the exact density drops at 25; 8 f_{5,25}(n) <= 5n+42", "computer-assisted", "lab/atlas_review_20261130/k5-cutoff25.md"),
    ("K5B7", "beta_5(D), 7 <= D <= 24", "beta_5(D) = 16/25; 25 f_{5,D}(n) <= 16n+96 with equality at n=19", "Atlas interval check; published cyclic capacity alpha(25,5)=16", "exact", "independent binary and gap-based upper checks; period-25 lower witness", "computer-assisted", "lab/atlas_review_20261130/k5-cutoff7.md"),
    ("NW6B1", "beta_3(D) for 52<=D<=64", "14/65 <= beta_3(D) <= 11/48 < 3/13", "Neon upper; Astra and parallel periodic lower witnesses", "two-sided", "sharp plateau endpoint 51 and certified width 43/3120 at 52", "computer-assisted", "lab/astra_prefix_crosscheck/cutoff52-lower.md"),
    ("AC422B", "beta_4(22)", "11/27 <= beta_4(22) <= 23/55", "Neon period-27 construction, Grok label search and larger-table Neon replay, 2026", "two-sided", "55 f_{4,22}(n) <= 23n+318 for every interval length; upper endpoint improves on 18/43 by 1/2365", "computer-assisted", "lab/cutoff22-23-55/README.md; grok-dossier/lab/prefix_cert/runs_k4_D22.txt; grok-dossier/lean-core/GrokFinite.lean; AC422V"),
    ("AST422", "beta_4(22)", "16/39", "Astra, December 2026; bounded-difference framework of Raff and Zeilberger", "exact", "ceil(16n/39) <= f_{4,22}(n) <= floor((16n+236)/39) for all n; 236 is sharp", "computer-assisted", "lab/cutoff22-future/README.md; lab/cutoff22-lower/Period78.lean; arXiv:0907.2831; priority: unverified"),
    ("AST423B", "beta_4(D), 23 <= D <= 26", "11/27", "Neon periodic word and Astra block certificates, December 2026", "exact", "27 f(4,D,n) <= 11n+166; matching prefix lower bound; intercept sharp", "computer-assisted", "lab/cutoff23-26/README.md; lean/Cutoff23Plateau.lean; arXiv:0907.2831; priority: unverified"),
    ("AGRB210", "beta_4(22)", "11/27 <= beta_4(22) <= 18/43", "Neon period-27 construction and Grok Round 5, 2026", "two-sided", "43 f_{4,22}(n) <= 18n+248 for every n; the exact density remains open", "computer-assisted", "grok-dossier/lab/prefix_cert/RESULTS.md; grok-dossier/lab/prefix_cert/runs_k4_D22.txt; grok-dossier/lean-core/GrokFinite.lean; GR210"),
    ("GRB205", "beta_4(22)", "11/27 <= beta_4(22) <= 13/31", "Neon lower witness and Grok upper certificate, 2026", "two-sided", "31 f_{4,22}(n) <= 13n+178; NW6B2 retains the earlier finite certificate", "computer-assisted", "grok-dossier/lab/prefix_cert/RESULTS.md; grok-dossier/lean-core/GrokFinite.lean; GR205"),
    ("NW6B2", "beta_4(D), D from 11 to 22", "27/56 at 11, 33/70 at 12..13, 8/17 at 14..16, 5/11 at 17..21, and [11/27,7/16] at 22", "Neon 2026", "exact and two-sided", "four-term cutoff words and uniform finite surplus inequalities", "computer-assisted", "neon4-dossier/tsotchke-bridge/results/beta4_D11_22_exact_cert.txt"),
    ("AHB01", "H_4 and (Z/4Z)^3, four distinct right-power progression sites", "32/64 versus 36/64, gap 1/16", "MCode and independent atlas replay; abelian value Elsholtz-Pach 2020", "exact", "right powers on 64 sites vs the equal-order abelian model", "computer-assisted", "lab/astra_heisenberg/README.md; doi:10.1007/s10623-020-00769-0"),
    ("ASB14", "beta_3(39..51)", "beta_3(D) = 3/13 exactly for every 39 <= D <= 51; D=52 is the first unresolved cutoff", "Astra 2026-12-01 (cutoff-39 positive-prefix certificate + period-52 witness)", "exact", "13 f_39(n) <= 3n + 85; 11,481,450 histories, 11,504,656 queue visits, 11,503,082 verified inequalities, max label 85; the period-52 word 0,1,3,7,8,10,18,32,37,38,41,43 gives the lower bound and fails at step 52", "computer-assisted", "lab/astra_prefix_crosscheck/cutoff39.md; lab/astra_prefix_crosscheck/cutoff39.tsv"),
    ("ASB08", "gamma_(p+1)(2), p odd prime", "(p-1)/p, attained at {1,2}", "Codex atlas 2026", "exact", "prime-successor progression lengths", "derived", "seats/astra-pair-formulas.md"),
    # --- Neon 4 Wave 4 transcript variant theorems (NTB) ---
    ("NTB01", "k=3, holographic membrane r_3^partial(N)", "r_3^partial(N) = 4 for every N >= 5; for N >= 8 the only valid set is {0, 1, N-2, N-1}", "Neon 4 Wave 4 2026-11-30 (Lean 4.35.0)", "exact", "the transcript's object #3 is fully settled; three theorems, zero sorryAx, zero Classical.choice", "proof-checked", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.1 (holographic_membrane_only_boundary_four)"),
    ("NTB02", "k=3, carryless XOR r_3^oplus(N)", "r_3^oplus(N) >= floor(N/2) = Theta(N); exact value 17 at N = 31 (density 0.5484)", "Neon 4 Wave 4 2026-11-30 (Lean + Rust)", "lower", "the transcript's Option B conjecture of a power law or Behrend decay is refuted; the odd-popcount set is a witness", "proof-checked", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.1 and 2.2"),
    ("NTB03", "k >= 3, monotone-3-AP-free permutations r_k^perm(N)", "r_k^perm(N) = N for every k >= 3", "Neon 4 Wave 4 2026-11-30 (Lean; prior work Davis-Entringer-Graham-Simmons 1977)", "exact", "the transcript's object #20 is not new; the construction is a recursive parity split", "proof-checked", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.1 (parity_split_perm_monotone_3ap_free)"),
    ("NTB04", "k=3, parity-locked r_3^alt(N)", "r_3^alt(N) >= 2 floor(N/4) = Theta(N); m(N) = 8 for N = 29..32", "Neon 4 Wave 4 2026-11-30 (Lean + Rust)", "lower", "the transcript's object #9 is linear-density, not sub-exponential; the exact constant in [1/2, 1] is open", "proof-checked", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.1 and 2.2"),
    ("NTB05", "k=3, Klein-bottle r_3^KB(N)", "r_3(floor(N/2)) <= r_3^KB(N) <= r_3(N)", "Neon 4 Wave 4 2026-11-30 (Lean 4.35.0)", "sandwich", "the transcript's object #1 has a sandwich; whether the ratio tends to 1 is open", "proof-checked", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.1 (klein_bottle_half_interval_valid)"),
    ("NTB06", "k=3, braid-word r_3^Braid(N)", "r_3(N) <= r_3^Braid(N) <= r_3(floor(N/2)) + r_3(ceil(N/2)) = o(N); exact 16 on N = 32..42", "Neon 4 Wave 4 2026-11-30 (Lean + Rust)", "sandwich", "the transcript's object #21 is sublinear, not merely not-positive-density; the exact ratio in [1, 2] is open", "proof-checked", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.1 and 2.2"),
    ("NTB07", "k=3, prime-complexity dual r_3^Omega(N)", "r_3^Omega(N) <= (floor(log2 N) + 1) r_3(N) = o(N)", "Neon 4 Wave 4 2026-11-30 (Lean 4.35.0)", "upper", "the transcript's object #25 is sublinear despite reaching 24/34 = 0.706 at N = 34; the loglog N factor is open", "proof-checked", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.1 (omega_dual_fiber_3ap_free)"),
    ("NTB08", "k=3, syndetic minimum gap tau_min(N)", "tau_min(N) >= N / (r_3(N) + 1)", "Neon 4 Wave 4 2026-11-30 (Lean 4.35.0)", "lower", "the transcript's Option A cannot have tau = O(log N) for large N; exact jumps at N = 1, 3, 9, 23, 34", "proof-checked", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.1 (syndetic_gap_size_lb) and 2.2"),
    ("NTB09", "k=3, AM-GM hybrid r_3^AM-GM(N)", "(6/pi^2 - o(1)) r_3(floor(N/2)) <= r_3^AM-GM(N) <= r_3(N)", "Neon 4 Wave 4 2026-11-30 (Rust + random-translation argument)", "sandwich", "the transcript's object #12 is asymptotically sandwiched, not merely conjectured; 14 splits on N = 1..42", "computer-assisted", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.2 and 3"),
    ("NTB10", "k=3, simultaneous midpoint erosion A_infty(N)", "A_infty(N) = {0, N-1} and the halting time T(N) = 1 for every N >= 3", "Neon 4 Wave 4 2026-11-30 (Lean 4.35.0)", "exact", "the transcript's object #5 collapses in one tick; the canonical erosion process is degenerate", "proof-checked", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.1 (midpoint_erosion_one_step_collapse)"),
    ("NTB11", "k=3, Cantor-to-Behrend crossover", "the first Behrend sphere slice (d, m) = (11, 14) beats Salem-Spencer at N = 27^11 = 5,559,060,566,555,523 (about 5.56 x 10^15)", "Neon 4 Wave 4 2026-11-30 (exact integer Kronecker DP)", "exact", "the transcript's 4.7 x 10^22 crossover is inflated by seven orders of magnitude; the exact integer is 27^11", "computer-assisted", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T02 (probe_behrend_horizon.py)"),
    ("NTB12", "k=3, disjoint 2-colour shells r_3^disj(N)", "r_3^disj(N) < N for every N >= 9, with the exact break at the van der Waerden threshold W(3,2) = 9; 19 at N = 26 against 2 r_3(26) = 22", "Neon 4 Wave 4 2026-11-30 (Rust)", "exact", "the transcript's Option C is capped by van der Waerden, not by packing; whether the ratio to 2 r_3(N) tends to 1 is open", "computer-assisted", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.2 and 3"),
    ("NTB13", "k=3, golden-ratio slope r_3^varphi(N)", "r_3^varphi(N) = N, because (c-b)/(b-a) = phi is irrational and has no integer solutions", "Neon 4 Wave 4 2026-11-30", "exact", "the transcript's object #19 is trivial without an explicit tolerance; only the tolerance version is meaningful", "derived", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 3"),
    ("NTB14", "k=3, Option D minimum-destruction greedy", "the greedy tracks about 1.22 N^(log_3 2): 259 against 256 at N = 5000, with no Behrend shell emerging", "Neon 4 Wave 4 2026-11-30 (Rust, N = 20..5000)", "empirical", "the transcript's Option D claim that curvature is discovered automatically is not supported: the greedy stays on the Cantor exponent", "computer-assisted", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md sec 2.2"),
    # --- MCode COMB-040 variant results (MCB) ---
    ("MCB08", "k=3, Klein-bottle variant r_3^KB(N)", "r_3^KB(1..24) = 1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,8,8,8,9,9; in particular r_3^KB(20) = 8 against r_3(20) = 9, and r_3^KB(N) = r_3(N) for every N = 1..19", "MCode 2026-11-30 (COMB-040)", "exact", "the source dossier's Klein-bottle VALUE is right while its witness and its argument are not; the value is now computed, not asserted", "computer-assisted", "mega-atlas research/runs/COMB-040_erdos142_variants/results/variants.json (commit cb6b6cc)"),
    ("MCB09", "k=3, carryless XOR variant r_3^oplus(N)", "r_3^oplus(1..24) = 1,2,3,3,4,4,5,5,6,6,7,7,7,8,9,9,9,9,10,10,11,12,12,12; the variant reproduces the dossier's published xor_shift sequence on all 24 overlapping values", "MCode 2026-11-30 (COMB-040)", "exact", "the carryless-binary variant is Theta(N) at these scales, so the dossier's Option B conjecture of a power law is refuted at the first rung", "computer-assisted", "mega-atlas research/runs/COMB-040_erdos142_variants/results/variants.json (commit cb6b6cc)"),
    ("MCB10", "k=3, AM-GM hybrid variant r_3^AM-GM(N)", "r_3^AM-GM(1..24) = 1,2,2,3,3,4,4,4,5,5,6,6,6,7,7,8,8,8,8,8,9,9,9,10; the variant reproduces the dossier's published am_gm sequence on all 24 overlapping values", "MCode 2026-11-30 (COMB-040)", "exact", "squarefree plus 3-AP-free sits below r_3(N) wherever it differs, by 14 splits on the full range", "computer-assisted", "mega-atlas research/runs/COMB-040_erdos142_variants/results/variants.json (commit cb6b6cc)"),
    ("MCB11", "k=3, ten finite variants of the extremal object", "21 series over 10 variants computed for N = 1..24 by two independent methods per variant: 504 instances checked, 0 disagreements, 0 errors, 0 witness failures", "MCode 2026-11-30 (COMB-040)", "exact", "covers the parity-locked variant (its extra prohibition is redundant), the bounded-gap variant, the modular variant for p in {3, 5, 7, 11, 13}, the gap-sequence variant, the twin-disjoint variant and the minimum size of a saturated (maximal) 3-AP-free set", "computer-assisted", "mega-atlas research/runs/COMB-040_erdos142_variants/results/variants.json (commit cb6b6cc)"),
    # --- MCode COMB-041 tsotchke results (MCB) ---
    ("MCB12", "k=4, distinct right-power progressions in finite H_m and cyclic Z/m",
     "The maximum in H_3 is 27/27 and in H_4 it is 32/64. H_4 has 3584 ordered tuples, 1664 rotation classes and 832 distinct four-site supports. The cyclic maxima are 3/3, 3/4 and 3/5 at m=3,4,5. The original H_5 solver timed out on 125 sites with 3875 distinct supports.",
     "MCode 2026-11-30 (COMB-041, SciPy/HiGHS)", "exact",
     "The order-64 controls at k=4 give maxima of 28 in (Z/8)^2 and 36 in (Z/4)^3. The original cyclic comparison uses groups of different sizes. See AHEIS1, AHEIS4 and AHEIS6. The libirrep computations are recorded in MCB13.",
     "computer-assisted", "mega-atlas research/runs/COMB-041_tsotchke_attacks/results/comb041.json; lab/astra_heisenberg/README.md"),
    ("MCB13", "k=4, sample SU(2) representation computations", "Wigner-D unitarity 6.66e-16; Clebsch-Gordan coefficient = 0.7071067811865475 = 1/sqrt(2); small-d orthogonality off-diagonal 9.2e-17", "MCode 2026-11-30 (COMB-041 via tsotchke libirrep.dll)", "numerical", "floating-point checks of representation identities in libirrep, separate from the finite group optimization", "computer-assisted", "mega-atlas research/runs/COMB-041_tsotchke_attacks (COMB-041 NOTES.md)"),
    # --- MCode COMB-042 quantum-walk results (MCB) ---
    ("MCB15", "k=3, Hadamard walk with a 15-site progression-free defect set in [1,40]",
     "At step 40 among all 20 maximum supports, the Cantor support uniquely maximizes origin return at 61024094993/137438953472. Its position-coin participation number is 5.317265 to six decimals and ranks 16th in increasing order. The smallest is 2.525265 to six decimals.",
     "MCode COMB-042 and Codex exhaustive integer replay", "exact",
     "Coin and defect phases, origin, initial state and observation time are fixed. The concentration ranking depends on the observable. Earlier random controls contain 9 and 11 sites.",
     "computer-assisted", "lab/comb042_replay/README.md and the pinned COMB-042 source cited there"),
    # --- MCode COMB-043 controlled comparison (MCB) ---
    ("MCB16", "k=4 and k=5, distinct right-power progressions on 64 coordinate triples",
     "The maximum progression-free sizes for the additive group (Z/4)^3 and H_4, respectively, are 36 and 32 at k=4, and 64 and 48 at k=5. At k=5 the additive group has no distinct-term progression. H_4 has 1024 ordered five-tuples and 512 distinct five-point supports.",
     "MCode 2026-11-30 (COMB-043), with an independent coset proof at k=5", "exact",
     "Both groups use the same triples. The H_4 multiplication adds the term x*v to the central coordinate. Its 16 order-eight increments generate the five-term progressions. See MC28 and AH5T1 for the upper bound and witness.",
     "computer-assisted", "mega-atlas research/runs/COMB-043_nilpotent_vs_abelian/results/comb043.json; lab/astra_heisenberg/five_term.py"),
    # --- MCode COMB-044 cocycle ladder (MCB) ---
    ("MCB17", "k=4,5; numerical coset-row maximization on the additive and Heisenberg groups",
     "At m=4 COMB-044 reports objective 36/32 (additive/Heisenberg) for k=4 and 64/48 for k=5, matching the independently established extrema. At m=5 all four 775-row runs timed out. The solver reported upper estimates 58/59 for k=4 and 89/89 for k=5; all four size fields are null.",
     "MCode COMB-044; source hashes and geometric comparisons in the correction note", "upper",
     "Coset cardinalities are necessary in general. Even on H_4 they admit forbidden progressions. At m=5 these rows characterize feasibility for k=4,5. Literature and odd-modulus straightening give [42,44] for k=4 and [70,73] for k=5 for both groups.",
     "reported", "lab/astra_heisenberg/coset_relaxation.md; lab/astra_heisenberg/CosetCounterexample.lean; lab/astra_heisenberg/CosetRelaxation.lean"),
])


BOUNDS.append((
    "AS13F", "k=3, forbidden steps exactly 1 and 3 on an interval of n sites",
    "The exact maximum is ceil(4n/7) for every n except 5, where it is 4.",
    "Codex, 30 November 2026", "exact",
    "The least uniform constant C in 7 f(n) <= 4n+C is 8. The limiting density is 4/7.",
    "proof-checked", "lab/sparse_formal/OneThreeDensity.lean: SparseSteps.OneThree.maximum_formula"))

# Grok seat correction/annotation rows (merge 2026-11-30). Originals are kept unchanged;
# each row names the row it corrects. See seats/MERGE_LOG.md.
BOUNDS.extend([
    ('B006R', 'k=3', 'r_3(N) <= N (log log N)^6 / log N', 'Sanders 2011', 'upper', "correction row for B006 (B006 prints exponent 5 on log log; Sanders' bound has exponent 6); seat R04, FINDINGS GR04", 'reported', 'Ann. Math. 174 (2011) 619-636; quoted with (log log N)^6 in arXiv 2302.05537 introduction'),
    ('B014N', 'k>=4', 'strength position of B014: exp(-c (log log N)^(1+eta)) is stronger than B011 (Green-Tao, (log N)^(-c) = exp(-c log log N)) and B012 (Leng-Sah-Sawhney, exp(-(log log N)^(c_k)), c_k<1); weaker than the paper-only B013', 'synthesis (Grok seat)', 'strength-note', "annotation row for B014 'kernel-checked weaker bound': weaker only than B013; seat R03, FINDINGS GR03", 'derived', 'B011, B012, B013, B014'),
    ('B032R', 'cap set F_3^n', '2.2292^n <= r_3(F_3^n) <= 2.756^n (2.2296^n starred, LaVerdi 2026)', 'Lu 2026; Ellenberg-Gijswijt 2017', 'bounds', "correction row for B032: lower base 2.2 is stale (Edel 2004 2.2173, FunSearch 2.2202, Lu 2026 2.2292); 'Edell' is Edel; seat R07, FINDINGS GR07", 'reported', 'arXiv 2611.30110; teorth/optimizationproblems constants/4a.md'),
    ('B035R', 'R(3,k)', '(1/2+o(1)) k^2/log k <= R(3,k) <= (1+o(1)) k^2/log k', 'Hefty-Horn-King-Pfender 2025 (lower); Shearer 1983 (upper)', 'bounds', "correction row for B035: order k^2/log k known (Ajtai-Komlos-Szemeredi; Kim) but the constant is not; '~ with constant 1' is wrong; seat R05, FINDINGS GR05", 'reported', 'arXiv 2510.19718'),
    ('B037R', 'distinct distances', 'Omega(N/log N) <= D(N) <= O(N/sqrt(log N))', 'Guth-Katz 2015; Erdos grid', 'bounds', 'correction row for B037: exponent 1 is settled in the plane; only the power of log N is open; seat R10, FINDINGS GR10', 'reported', 'Ann. Math. 181 (2015)'),
    ('B038R', 'van der Waerden W(2,k)', 'lower of order 2^k/k (Berlekamp: W(2,p+1) >= p 2^p for prime p); upper tower-type, W(r,k) <= 2^2^(r^2^2^(k+9)) (Gowers)', 'Berlekamp 1968; Gowers 2001', 'bounds', "correction row for B038: the upper bound is not exponential; label 'verified' with source 'classical' lacks provenance; seat R06, FINDINGS GR06", 'reported', 'Gowers, GAFA 11 (2001)'),
    ('B039R', 'Hales-Jewett density', 'solved (qualitative)', 'Furstenberg-Katznelson 1991 (ergodic); Polymath 2012 (combinatorial)', 'theorem', "correction row for B039: author/year fields 'Polymath 2016' and 'Annals 2017' are wrong; seat R09, FINDINGS GR09", 'reported', 'J. Anal. Math. 57 (1991); Ann. Math. 175 (2012)'),
    ('B040R', 'Kakeya in R^3', 'every Kakeya set in R^3 has Minkowski and Hausdorff dimension 3', 'Wang-Zahl 2025', 'theorem', "correction row for B040 comment 'real case open': R^3 is solved; open for n>=4; seat R08, FINDINGS GR08", 'reported', 'arXiv 2502.17655'),
    ("MCB01", "k=4,D=7", "beta_4(7) = 6/11", "MCode 2026-11-30", "bounded-difference",
     "MCode independently reproduced 6/11 with a period-11 witness and a matching upper certificate. Raff and Zeilberger's printed table gives 6/11 at D=7 and D=8 for k=4.",
     "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json; Raff and Zeilberger (2009), p. 2, https://arxiv.org/pdf/0907.2831"),
    ("MCB02", "k=4,D=8", "beta_4(8) = 6/11", "MCode 2026-11-30", "bounded-difference", "k=4 plateau 6/11 at D=7..8; independent confirmation of MCB01", "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB03", "k=5,D=6", "beta_5(6) = 11/17", "MCode 2026-11-30", "bounded-difference", "first value past the published k=5 range (was D<=5); witness period 34", "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB04", "k=3,D=14..16", "beta_3(14) = beta_3(15) = beta_3(16) = 6/19 (independent confirmation of B043)", "MCode 2026-11-30 (third implementation)", "bounded-difference", "tropical max-plus cycle mean with potential certificate plus HiGHS cyclic MILP; agrees with B043 and with the period-19 word 0000000101001100101", "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB05", "cyclic Roth function cap_3(Z_p)",
     "MCode returned numeric optima at 52 of the 58 periods from 3 through 60. Its entries at 53, 55, 56, 57, 58, 59 and the separate attempt at 177 are null.",
     "MCode 2026-11-30", "exact",
     "All 52 reported values agree with the archived OEIS A304884 table. In particular cap_3(Z_27) = 8. See ACAP1 for the scope correction and GR106 for Grok's separate results.",
     "computer-assisted", "mcode-lab/results/roth_caps_cache.json; mcode-lab/results/roth_escape.json; erdos142-opus-computation/delta_d2rb/oeis/b304884.txt"),
    ("MCB06", "k=3,D=12", "the extremizer of beta_3(12) = 56/177 is NOT 3-term-progression-free: it contains a step-13 triple; the best fully progression-free density at any period p >= 13 is cap_3(Z_19)/19 = 6/19; margin 56/177 - 6/19 = 2/3363", "MCode 2026-11-30", "bounded-difference", "Roth escape at D=12; the only cutoff in 1 <= D <= 16 whose extremizer is not progression-free", "computer-assisted", "mcode-lab/results/roth_escape.json"),
    ("MCB07", "k=3,D=1..16", "minimal realising period of the certified extremizer: 3,3,4,9,9,9,9,9,10,11,12,177,19,19,19,19", "MCode 2026-11-30", "bounded-difference", "the period can jump 9 -> 177 -> 19; a witness search bounded at 40 cannot see the D=12 optimum", "computer-assisted", "mcode-lab/results/roth_escape.json"),
])

BOUNDS.append(("AML2B", "k=3, steps [19] union {21,27}", "beta <= 384/1321",
               "Codex atlas 2026", "upper", "neighbor-conditioned run counts, all 19,925,242 edges",
               "computer-assisted", "lab/astra_multilag/local_result.json; lab/astra_multilag/README.md"))
BOUNDS.append(("ASA1B", "full first-round SA, 3-AP hypergraph of [N]", "LP optimum = 4N/7 for all N >= 11",
               "Codex audit and Neon moment witness 2026", "exact relaxation", "finite rational duals plus block restriction",
               "computer-assisted", "seats/astra-full-sa.md; lab/astra_sa_blocks/certificates.json"))

BOUNDS.append(("APS1B", "full first lift plus PSD, interval 3-APs", "(N+1)/2 <= G(N) <= (N+L-1)(L+1)/(2L) for N>=7,L>=1",
               "Codex audit 2026, extending Dash 2001", "finite relaxation", "limiting singleton mass density exactly 1/2",
               "derived", "seats/astra-psd-windows.md"))
BOUNDS.append(("APS2B", "first PSD lift versus first linear lift, interval 3-APs", "G(N) equals F(N) through N=14 and is strictly less for every N>=15",
               "Codex audit 2026", "exact separation threshold", "positive moment witnesses through 14 and seven rational separating bounds",
               "computer-assisted", "lab/astra_psd_onset/README.md"))

BOUNDS.extend([
    ("CDXSAT1B", "inclusion-maximal k-AP-free subset of [N], size s; k ≥ 3",
     "(k−2)(N−s) ≤ k binom(s,2)", "Atlas incidence proof, 2026",
     "finite saturation", "count pairs of occupied sites in a progression with one missing site",
     "proof-checked", "lean/SaturationIncidence.lean: Erdos142Patched.Saturation.saturation_pair_incidence; ATLAS.md §8.1"),
    ("CDXSAT2B", "inclusion-maximal k-AP-free subset of [N], size s; k ≥ 4",
     "floor((k−2)/2)(N−s) ≤ 2 binom(s,2)", "Atlas incidence proof, 2026",
     "finite saturation", "count equally spaced triples with the omitted site at one end",
     "derived", "ATLAS.md §8.1; papers/suite/ERRATA-2026-12-01.md"),
])

BOUNDS.extend([
    ("CDX54EX", "four-term cyclic avoidance, period 54, steps 1 through 27", "exact maximum = 18 sites",
     "Atlas, December 2026", "exact in restricted family", "explicit witness; native threshold-19 exhaustion and independent coset-support enumeration",
     "computer-assisted", "lab/cutoff27-period54/verify_period54.py; lab/cutoff27-period54/README.md; priority: unverified"),
    ("CDX54B", "four-term cyclic avoidance, period 54, steps 1 through 27", "occupied sites ≤ 21",
     "Atlas coset proof, December 2026", "finite upper", "three residue classes, each with at most seven occupied sites",
     "proof-checked", "lean/Cutoff27Period54.lean: period54_cap; lab/cutoff27-period54/README.md; AST427PER; priority: unverified"),
    ("AST427B", "four-term bounded differences, cutoffs 27 through 34", "2/5 ≤ β₄(D) ≤ 11/27",
     "Atlas, December 2026; bounded-difference framework of Raff and Zeilberger", "two-sided",
     "period-35 lower bound at every length; inherited affine upper bound; width 1/135",
     "computer-assisted", "lean/Cutoff27Period35.lean; lab/cutoff27-period35/README.md; arXiv:0907.2831; priority: unverified"),
    ("AST427PER", "four-term cutoffs 27 to 34, periodic words of period at most 81", "maximum periodic density = 2/5",
     "Atlas, December 2026", "exact in restricted family", "14 occupied sites in period 35; all candidate weights above 2/5 exhausted for periods 28 through 81",
     "computer-assisted", "lab/cutoff27-period35/periods28-81.tsv; lab/cutoff27-period35/verify.py; arXiv:0907.2831; priority: unverified"),
])

# Lane E (2026-12-01): new lower bound (Elsholtz-Roth) and counting application (Yang).
# Labels: reported (preprints, unrefereed, not replayed here). See docs/research/AUDIT_20261201_laneE.md.
BOUNDS.extend([
    ("ERB01", "k=3", "r_3(N) >= N exp(-(C'+o(1)) sqrt(ln N)) with C' = C sqrt(ln 2) < 2.17035",
     "Elsholtz-Roth 2026 (preprint, submitted 2026-11-30)", "lower",
     "natural-log form of ERB02; from the paper's enclosure 0.55499308 <= r_inf <= 0.55499309 the constant is 2.17034488 <= C'_inf <= 2.17034492 (Lane E recomputation); improves EHPS 2.220039 (B008) and 555tery 2.219010 (B050); exponent stays 1/2",
     "reported", "arXiv:2611.40206v1 Thm 1.2 (abstract and theorem read 2026-12-01); not replayed"),
    ("ERB02", "k=3", "r_3(N) >= N 2^(-(C+o(1)) sqrt(log_2 N)) with C = 2 sqrt(log_2(r_inf^-2)) < 2.60685",
     "Elsholtz-Roth 2026 (preprint, submitted 2026-11-30)", "lower",
     "base-2 form as printed; previous constant 2 sqrt(log_2(24/7)) = 2.666539 (B009); 2.60684987 <= C_inf <= 2.60684992 from the paper's enclosure of r_inf (Lane E recomputation)",
     "reported", "arXiv:2611.40206v1 abstract; Thm 1.1(a), Thm 1.2"),
    ("ERB03", "three-term progression-free subsets of (Z/mZ)^n, fixed m >= 2",
     "r_3((Z/mZ)^n) >= (c m)^(n - O(log n)) with c = 0.554993 (r_inf in [0.55499308, 0.55499309])",
     "Elsholtz-Roth 2026 (preprint, submitted 2026-11-30)", "lower",
     "previous c = sqrt(7/24) = 0.540062 (Elsholtz-Proske-Sauermann lifting); explicit floor T_1000 gives c = 0.55497; includes F_p^n for fixed prime p",
     "reported", "arXiv:2611.40206v1 abstract; Thm 1.1(b)-(c)"),
    ("ERB04", "k=3, low-dimensional reducible sets",
     "dimension 2, 3, 4 reducible sets give C < 2.65675, 2.62894, 2.62468 (base 2), i.e. C' < 2.21189, 2.18874, 2.18519 (natural logs)",
     "Elsholtz-Roth 2026 (preprint, submitted 2026-11-30)", "lower",
     "the two-dimensional set of area about 0.294313 > 7/24 already beats 555tery 2.219010 (B050); natural-log values are Lane E conversions C sqrt(ln 2), rounded to five places",
     "reported", "arXiv:2611.40206v1 Thm 1.3"),
    ("YAB01", "k >= 3 fixed; a_k(n) = number of k-AP-free subsets of [n]",
     "a_k(n) = 2^((1+o(1)) r_k(n)) as n -> infinity through a set of logarithmic density one, chosen independently of k",
     "Tianchi Yang 2026 (preprint, submitted 2026-11-29)", "counting",
     "outlined application of hypergraph containers with deferred constraints, not a full proof; earlier: log a_k(n) = O_k(r_k(n)) for infinitely many n (Balogh-Liu-Sharifzadeh), for all n with constant one for infinitely many n when k >= 5 (Morris-Ortega-Rue)",
     "reported", "arXiv:2611.39808v1 Sec. 5.2, Thm 5.2 (read 2026-12-01)"),
    ("STR01", "k=3",
     "r_3(N) >= N exp(-(C'+o(1)) sqrt(ln N)) with C' = sqrt(2 ln(1/mu)) = 2.21992685... (printed 2.219927)",
     "Strjker 2026 (Zenodo software record, 29 Nov 2026)", "lower",
     "18-cell 4-D torus block; exact volume mu = 44111015246018168349116613089/518400000000000000000000000000 > (7/24)^2 = 49/576; improves EHPS 2.220039 (B008) but is weaker than 555tery 2.219010 (B050) and than Elsholtz-Roth C' < 2.17035 (ERB01); exponent stays 1/2; volume-to-constant arithmetic checked 2026-12-01 (Grok); construction and Lean not re-derived here",
     "reported", "doi:10.5281/zenodo.24664164 (v1.0.0, record and title read 2026-12-01); github.com/dhrstrijker/erdos-142-d4-block"),
    ("STR02", "k=3",
     "r_3(N) >= N 2^(-(C+o(1)) sqrt(log_2 N)) with C = sqrt(2 log_2(1/mu)) = 2.66640388... (printed 2.666404)",
     "Strjker 2026 (Zenodo software record, 29 Nov 2026)", "lower",
     "base-2 form of STR01; previous EHPS constant 2.666539 (B009); weaker than Elsholtz-Roth C < 2.60685 (ERB02)",
     "reported", "doi:10.5281/zenodo.24664164 (v1.0.0); same volume as STR01"),
    ("OP64Z", "Four distinct sites in a four-term progression of Z_64",
     "maximum 24 of 64 (3/8 exact; unique minimum among all 11 abelian groups of order 64)",
     "Atlas Opus/Antigravity lane 2026-12-02", "exact",
     "double-independent proof closing OI07: standalone C++20 bitmask parity split (14,768 size-13 even cosets) and 78 AGL(1,Z_32) CaDiCaL DRAT/RUP proofs (73,067 RUP lines) verified by stdlib lab/sat/verify_rup.py + RUP(Z_32 ≤ 13); witness and upper_Z64_26_of_Z32 kernel-checked in lean/Order64Abelian.lean",
     "computer-assisted", "lab/z64_control/order64_census.json; lab/z64_control/order64_parity_solver.cpp; lean/Order64Abelian.lean; AHB04; priority: unverified"),
    ("OP64A", "Four distinct sites in a four-term progression across all 11 abelian groups of order 64",
     "exact spectrum {64, 48, 40, 40, 36, 32, 32, 28, 26, 26, 24}; Z_2-factor doubling alpha_4(Z_2 x G) = 2 alpha_4(G) for any group with no element of order 3",
     "Atlas Opus/Antigravity lane 2026-12-02", "exact",
     "5 of 11 exact equalities proved in zero-Mathlib Lean 4.35.0 via z2_doubling; all 12 witnesses (incl. H_4 = 32) kernel-checked; Z_4 x Z_16 = 26 < 28 = Z_8^2 proved via dual orthogonal y- and x-parity C++20 splits despite equal 1,632 4-AP count",
     "proof-checked", "lean/Order64Abelian.lean: z2_doubling, exact_Z2_6, exact_Z2_4xZ4, exact_Z2_3xZ8, exact_Z2_2xZ4_2, exact_Z2_2xZ16; lab/z64_control/README.md; AHB04; priority: unverified"),
    ("OP513U", "Full vs intra-AP round-2 Sherali-Adams on interval 3-APs (GrokU.UFull vs GrokU.U)",
     "GrokU.U N ≥ 4N/7 for all N (so U(17) < 17/2 fails for GrokU.U); repaired GrokU.UFull satisfies UFull 10 ≤ 137/27 < 40/7 ≤ U 10 and UFull_lim ≤ 137/270 unconditionally",
     "Atlas Opus/Antigravity lane 2026-12-02", "separation",
     "kernel-proved formalization bug E33 in GrokU.lean:51 plus sound general rational dual verifier UFull_le_of_dualCert, live kernel check of 116-term sa_N10.json, Fekete limit, block-cover induction N ≥ 17, and N ≤ 16 lower half",
     "proof-checked", "grok-dossier/lean-ci/proofs/GrokThm513.lean; lab/atlas_review_20261130/sa_N10.json; AGRB1; priority: unverified"),
])

with (ROOT / "BOUND_ZOO.csv").open("w", newline="", encoding="utf-8") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["id", "object", "bound", "author_year", "type", "shape", "label", "source"])
    w.writerows(BOUNDS)

# ---------------------------------------------------------------------------
# ZONES
# ---------------------------------------------------------------------------
ZONE_DEFS = [
    ("Everything", "What is the whole landscape?", "H", ["bound zoo", "method zoo", "people/citation graph", "status/prize map"]),
    ("Anything", "What adjacent result can be imported?", "H", ["cap sets", "sum-free/Sidon", "Ramsey/no-three-in-line", "Kakeya/Ruzsa"]),
    ("All", "What is true for all k, all N, all D?", "H", ["uniformity in k", "diagonal k~log N", "universality", "phase diagram"]),
    ("Nothing", "What if there is no formula, no limit, no construction?", "H", ["non-convergence", "incomputability/independence", "no matching bound", "trivial cases"]),
    ("Opposite", "What is the dual/complement/inverse?", "H", ["covering number", "AP-rich complement", "minimal span", "negation/counterexample"]),
    ("Distorted", "How does the answer change under variants?", "H", ["short APs", "weighted/polynomial APs", "cyclic/function-field/p-adic", "growing k"]),
    ("Weird", "What strange objects exist?", "H", ["Behrend sphere", "greedy/Stanley", "Moser-de Bruijn/Cantor", "plateaus/hard pocket"]),
    ("Unknown", "What nobody has checked?", "H", ["dark literature", "unreplicated proofs", "missing constants", "untested asymptotics"]),
    ("Bizarre", "What far analogies transfer?", "M", ["RG", "spin glass", "coding/sphere", "music/biology/architecture"]),
    ("Strange", "Who, when, why?", "M", ["timeline", "prize economy", "2009 poll", "AI disruption"]),
    ("Insane", "What are the wild cards?", "M", ["new mathematics", "no-formula", "AI proof", "retirement"]),
    ("Psycho", "What is the AI-proof ecosystem doing?", "H", ["OpenAI 2026", "Bloom hiatus/teorth freeze", "hostile seats", "trust crisis"]),
    ("Creepy", "What do the exact values show?", "H", ["A003002-A003005", "records/plateaus", "hard pocket", "SAT phase transition"]),
    ("Unusual", "What do other number systems say?", "M", ["function fields", "p-adics/adeles", "finite groups/matrix rings", "non-Archimedean"]),
    ("Uncanny Valley", "Where do data and truth diverge?", "H", ["pre-asymptotic", "false fits", "crossover", "finite-size scaling"]),
    ("Nonsense", "What are the common misreadings?", "H", ["myths", "false friends", "AI slop", "telephone game"]),
    ("Illogical", "What is the logical form?", "H", ["formula class", "quantifier/gauge", "formalisation bugs", "independence"]),
    ("Irrational", "What are the constants and beliefs?", "M", ["constant zoo", "priors", "prize inflation", "prediction market"]),
    ("Unreasonable", "Why is it so effective/so hard?", "M", ["method lock-in", "prize mismatch", "198 pages vs 1.1M lines", "hope"]),
    ("Meta", "How does the atlas know itself?", "H", ["claim graph", "corecursive dedupe", "seats/merge", "VOI/self-audit"]),
]
ZONE_FINDINGS = {
    "Everything": "corrected frontier 1/6; D-flow missing from prior dossier",
    "Anything": "entropy bridge; saturation dual; bounded-difference model; countermodel",
    "All": "three scales N,D,k; unequal iterated density limits in N and k",
    "Nothing": "countermodel; Salem-Spencer two limits; naive LP linearity",
    "Opposite": "saturation; hitting set; S_k adjoint; beta_k(D) dual",
    "Distorted": "bounded differences; short APs; period jumps",
    "Weird": "56/177; 177-cycle; 96,847 states; period 19; ternary Cantor",
    "Unknown": "slow variation; large-D beta; exceptional cutoffs; Kiral claim",
    "Bizarre": "RG in three scales; entropy/stat-mech; 177-cycle as crystal",
    "Strange": "2026 AI race: Raghavan, Kiral, Pollard-Codex, MOR, OpenAI",
    "Insane": "no-limit; new mathematics; retirement; AI solves it",
    "Psycho": "AI-generated manuscripts; verification crisis; formal/informal split",
    "Creepy": "exact values; plateaus; ratios; hard pocket; 2/3363 drop",
    "Unusual": "Salem-Spencer two limits; function fields; finite groups",
    "Uncanny Valley": "pre-asymptotic; Behrend constant 2.45-10.97; small-N trap",
    "Nonsense": "1/9 outdated; shape-pinned-down too strong; AI-solved myth",
    "Illogical": "four targets; gauge; vacuity; countermodel; 3<=k bug",
    "Irrational": "constants; beliefs; 2009 poll; prize; prediction market",
    "Unreasonable": "1/6 vs 1/2; method lock-in; 198 pages vs 1.1M lines",
    "Meta": "three fixed points; dedupe; finite-range lattice as dedupe case",
}
with (ROOT / "ZONES.csv").open("w", newline="", encoding="utf-8") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["zone", "lens", "core_question", "yield", "status", "key_findings"])
    for zone, question, yield_, lenses in ZONE_DEFS:
        for lens in lenses:
            w.writerow([zone, lens, question, yield_, "mapped", ZONE_FINDINGS[zone]])

# ---------------------------------------------------------------------------
# PORTALS
# ---------------------------------------------------------------------------
PORTALS = [
    ("cap sets F_3^n", "polynomial method; slice rank; 2.2292^n vs 2.756^n", "near", "theorem", "low", "compare exponent bases"),
    ("sum-free sets", "exact N/2; top-half construction", "near", "theorem", "low", "Ruzsa comparison"),
    ("Sidon sets", "sqrt(N); Erdos-Turan; greedy/Singer", "near", "theorem", "low", "energy comparison"),
    ("difference sets", "Singer difference sets; cyclic codes", "near", "theorem", "low", "AP code scheme"),
    ("dissociated sets", "entropy; Freiman dimension", "near", "theorem", "low", "rank/entropy bound"),
    ("Freiman homomorphisms", "small doubling structure", "near", "theorem", "low", "inverse theorem test"),
    ("Bohr sets", "almost periodicity; density increment", "near", "theorem", "low", "beta function"),
    ("Ruzsa translation-invariant", "generic power-law vs AP subpower", "medium", "heuristic", "medium", "degeneracy test"),
    ("additive energy/BSG", "structure vs randomness; U^2 inverse", "near", "theorem", "low", "energy of Behrend"),
    ("higher-order Fourier", "U^{s+1} inverse; nilsequences", "near", "theorem", "low", "LSS audit"),
    ("ergodic theory", "Furstenberg correspondence; multiple recurrence", "near", "theorem", "low", "quantitative ergodic"),
    ("entropy decrement", "qualitative Szemeredi", "near", "theorem", "low", "entropy bridge"),
    ("hypergraph removal", "qualitative; containers", "medium", "theorem", "medium", "container bound"),
    ("hypergraph containers", "independence bounds", "medium", "method", "medium", "AP container"),
    ("flag algebras", "Turan density; AP hypergraph", "medium", "method", "medium", "flag bound"),
    ("Ramsey theory", "R(3,k) ~ k^2/log k", "near", "theorem", "low", "matching-bound lesson"),
    ("van der Waerden", "coloring vs density; W(2,k) unknown", "near", "heuristic", "low", "coloring dual"),
    ("Hales-Jewett", "density version solved", "near", "theorem", "low", "line structure"),
    ("finite geometry", "arcs, ovals, blocking sets", "medium", "theorem", "medium", "polarity graph"),
    ("no-three-in-line", "2D line problem; n-2n", "medium", "heuristic", "medium", "dimension heuristic"),
    ("Kakeya", "finite field solved; real open", "medium", "heuristic", "medium", "polynomial method limit"),
    ("distinct distances", "N/sqrt(log N); geometric gap", "medium", "heuristic", "medium", "gap comparison"),
    ("convex geometry", "Brunn-Minkowski; midpoint-free; isoperimetry", "near", "method", "low", "discrete isoperimetry"),
    ("geometry of numbers", "Minkowski; lattice sphere packing", "medium", "theorem", "medium", "lattice construction"),
    ("coding theory", "constant-weight codes; Delsarte LP; Plotkin", "medium", "theorem", "medium", "AP association scheme"),
    ("sphere packing", "Behrend sphere; Hermite constant", "medium", "heuristic", "medium", "constant optimization"),
    ("LP/SDP", "integrality gap; Lasserre; SoS degree", "near", "method", "low", "level-1 gap"),
    ("proof complexity", "DRAT/LRAT; proof strength", "medium", "method", "medium", "certificate size"),
    ("model theory", "definability; o-minimality", "far", "heuristic", "high", "definability of r_k"),
    ("reverse mathematics", "proof strength of Szemeredi", "far", "heuristic", "high", "proof strength"),
    ("category theory", "adjunction; coalgebra; fixed point", "far", "metaphor", "high", "r adjoint S"),
    ("information theory", "MDL; Kolmogorov; VOI", "medium", "method", "medium", "formula compression"),
    ("game theory", "prize; mechanism design; prediction market", "near", "method", "low", "seat scoring"),
    ("dynamical systems", "RG; beta function; attractor", "medium", "heuristic", "medium", "three flows"),
    ("harmonic analysis", "Fourier; uncertainty; Bohr", "near", "theorem", "low", "uncertainty bound"),
    ("discrepancy theory", "lower bounds; constructions", "medium", "theorem", "medium", "discrepancy of Behrend"),
    ("extremal graph theory", "Turan; independence; containers", "near", "theorem", "low", "hypergraph analogy"),
    ("matroid theory", "independence; rank", "far", "heuristic", "high", "matroid AP"),
    ("design theory", "block designs; constant-weight codes", "medium", "theorem", "medium", "design construction"),
    ("combinatorial optimization", "ILP/SAT/CP; branch-and-bound", "near", "method", "low", "hard pocket"),
    ("SAT/CP", "exact values; hard pocket; DRAT", "near", "method", "low", "N=212"),
    ("numerical analysis", "finite-size scaling; fitting", "near", "method", "low", "data collapse"),
    ("statistical mechanics", "phase transition; RG; spin glass", "far", "heuristic", "high", "beta function"),
    ("percolation", "critical exponents; universality", "far", "heuristic", "high", "universality class"),
    ("turbulence", "intermittency; multifractal", "far", "metaphor", "high", "multifractal spectrum"),
    ("quantum chaos", "random matrices; spectral statistics", "far", "metaphor", "high", "spectral form factor"),
    ("random matrices", "eigenvalue bounds; spectral gap", "medium", "method", "medium", "AP operator"),
    ("conformal field theory", "universality; scaling", "far", "metaphor", "high", "scaling limit"),
    ("evolution", "fitness landscape; neutrality", "far", "metaphor", "high", "glassy landscape"),
    ("ecology", "coexistence; niche", "far", "metaphor", "high", "diversity"),
    ("neuroscience", "neural codes; sparse coding", "far", "metaphor", "high", "sparse code"),
    ("ML/AI", "benchmark; scaling laws; proof search", "medium", "method", "medium", "seat protocol"),
    ("proof assistants", "Lean/Coq; formalisation", "near", "method", "low", "vacuity proof"),
    ("cryptography", "codes; linear relations", "medium", "heuristic", "medium", "AP code"),
    ("networking", "scheduling; anti-synchronisation", "far", "metaphor", "high", "jitter"),
    ("music", "Euclidean rhythms; maximally even sets", "far", "metaphor", "high", "rhythm"),
    ("architecture", "anti-repetition; facade rhythm", "far", "metaphor", "high", "pattern"),
    ("law", "equal protection; strict scrutiny", "far", "metaphor", "high", "equally spaced"),
    ("medicine", "dose-response; space-filling design", "far", "metaphor", "high", "design"),
    ("climate", "teleconnections; periodicities", "far", "metaphor", "high", "cycles"),
    ("positional games Maker-Breaker", "k-AP Maker-Breaker thresholds; Hales-Jewett-Erdos-Selfridge", "near", "theorem", "low", "compare Maker thresholds with W(k)"),
    ("Fekete subadditivity", "liminf f(m+n)/f(m); when a limit constant exists", "near", "heuristic", "low", "state exactly which limit Fekete gives and which it does not"),
    ("opposite regime N versus k", "exact r_k(N) when k is bounded in terms of N; mod-2 and mod-6 casework", "near", "theorem", "low", "compute r_k(N) for k >= ceil((N+1)/2)"),
    ("Hardy-field LE functions", "exp and log closure: the candidate formula class for f_k", "near", "method", "low", "test membership of N/log N and N exp(-c sqrt(log N))"),
    ("non-orientable quotients", "Klein-bottle reflection wrapping of the midpoint relation", "medium", "heuristic", "medium", "compute the Klein-bottle optimum for N <= 60"),
    ("Zeckendorf numeration", "Fibonacci base; bidirectional carries; golden-ratio spheres", "medium", "heuristic", "medium", "construct and size a Fibonacci-digit sphere"),
    ("Hurwitz quaternions", "four-square theorem; non-commutative order; 4D lattices", "medium", "heuristic", "medium", "count lattice points on a 4D shell"),
    ("Stern-Brocot and continued fractions", "Farey mediants as projective midpoints", "medium", "heuristic", "medium", "define the mediant progression and compute small depth"),
    ("Collatz dynamics", "3x+1 preimage progressions; skewed weighted means", "medium", "heuristic", "medium", "compute the Collatz-twisted optimum for N <= 200"),
    ("topological persistence", "Vietoris-Rips barcodes; bounded-gap syndetic sets", "medium", "method", "medium", "compute the optimum under a cap on the maximum gap"),
    ("descriptive set theory", "Borel combinatorics; Hjorth turbulence on the space of extremal sets", "far", "heuristic", "high", "characterise definability of the extremal growth profile"),
    ("ultraproducts and Loeb measure", "nonstandard integers; Loeb averages over finite subsets", "far", "heuristic", "high", "state the internal ratio inside a nonstandard model"),
    ("non-commutative geometry", "quantum Bohr sets; Dixmier traces; the Type III_1 boundary", "far", "metaphor", "high", "define the quantum analogue of Bohr clumping"),
    ("condensed mathematics", "Clausen-Scholze; sheaves on profinite spaces", "far", "metaphor", "high", "state the analogue of the density increment"),
    ("homotopy type theory", "univalence; synthetic additive combinatorics", "far", "metaphor", "high", "formalise a tiny fragment of the D-flow"),
    ("set-theoretic geology", "Hamkins; the multiverse of arithmetic; independence", "far", "metaphor", "high", "state the independence hypothesis precisely"),
    ("Bekenstein and Lloyd bounds", "cosmological information and operation limits versus the 10^4343 horizon", "far", "metaphor", "high", "compute the horizon comparison explicitly"),
    ("hyperbolic embeddings", "Gromov hyperbolic spaces; Bruhat-Tits trees; negative curvature", "medium", "heuristic", "medium", "test whether hyperbolic midpoints forbid more"),
    ("acoustic diffraction", "autocorrelation spectral sets; Fabry-Perot; Bragg gratings", "medium", "heuristic", "medium", "compute the autocorrelation of a Behrend shell"),
    ("p-adic carry inversion", "carry-free digit coding in base p; p-adic valuations", "medium", "heuristic", "medium", "test carry-free constraints at p = 3 and p = 5"),
    ("game-theoretic poisoning", "adversarial deletion; Nash equilibria of maximal sets", "near", "method", "low", "compute the deletion threshold on a small board"),
    ("steganographic capacity", "axis-permutation invariance of a Behrend shell; hidden messages", "far", "metaphor", "high", "count the orbit of a shell under digit permutations"),
    ("oracle relativization", "noisy addition; does any proof of #142 relativize?", "far", "heuristic", "high", "define the noisy oracle and compute its optimum"),
    ("integer programming", "MILP branch and bound; cutting planes; the NP-hard wall", "near", "method", "low", "certify r_3(N) to N = 100 with HiGHS"),
    ("simplex and Caratheodory", "the LP dual certificate read as a combinatorial witness", "near", "method", "low", "read the dual certificate as a density decrement"),
    ("quasigroup and Moufang loops", "non-associative midpoints; relativistic velocity addition", "far", "metaphor", "high", "define the loop-progression relation"),
    ("group growth and Grigorchuk", "amenable versus non-amenable; groups of intermediate growth", "medium", "heuristic", "medium", "state the density threshold across the growth ladder"),
    ("IP-sets and Stone-Cech", "Hindman; syndetic and piecewise-syndetic dualities", "medium", "theorem", "medium", "state the chromatic saturation analogue"),
]
with (ROOT / "PORTALS.csv").open("w", newline="", encoding="utf-8") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["domain", "tunnel", "distance", "type", "risk", "first_experiment"])
    w.writerows(PORTALS)

# ---------------------------------------------------------------------------
# FINDINGS
# ---------------------------------------------------------------------------
F = []
def add(i, cls, zone, finding, evidence, nxt, status="open", label="reported"):
    F.append((i, cls, zone, finding, evidence, nxt, status, label))

# Statement & logic
add("S01","bug","Illogical","erdos_142 (k : Nat) lacks 3 <= k; k=0,1,2 degenerate.","FormalConjectures 142.lean","add 3 <= k","open","verified")
add("S02","hole","Illogical","answer is sorry; theorem satisfiable by answer := r; template not proposition.","Opus142Vacuity.lean","formula-class constraint","open","proof-checked")
add("S03","hole","Illogical","~[atTop] needs answer eventually nonzero; not asserted.","142.lean","add forall^f N, answer k N != 0","open","verified")
add("S04","issue","Illogical","teorth formal_status unformalized vs formalized yes are distinct but visually contradictory.","data/problems.yaml","document schema","open","verified")
add("S05","gap","Illogical","No formula class; explicit function undefined; tautology or ill-posed.","erdosproblems/142; SciNet","define class","open","verified")
add("S06","issue","Illogical","Non-trivial (d!=0) vs nonconstant (d>0) conventions differ for sets with 0/negatives.","142.lean; OpenAI paper","state convention","open","verified")
add("S07","error","Illogical","Prize inconsistency: $1000 (Er97c) vs $10000 (Er81).","erdosproblems/142","cite $10000 + note","open","verified")
add("S08","conflict","Illogical","'asymptotic far out of reach' vs the ask; order-of-magnitude called 'much more reasonable'.","erdosproblems/142","tier T1-T4","open","verified")
add("S09","gap","Illogical","No candidate asymptotic formula published.","Prove2Me; SciNet","state DEC and log-power","open","reported")
add("S10","blindspot","Illogical","'Common belief 1/2' is folklore, no published derivation.","Kalai 2024","formalise/test","open","reported")
add("S11","gap","Illogical","variants.isTheta lacks 3 <= k.","142.lean","patch","open","verified")
add("S12","issue","Illogical","variants.lower uses 1 < k; main uses none.","142.lean","unify","open","verified")
add("S13","issue","Illogical","answer codomain Nat -> Real, not nonnegative.","142.lean","check","open","verified")
add("S14","gap","Illogical","'explicit' not defined.","SciNet","define","open","verified")
add("S15","gap","Illogical","Fixed k vs uniform k not distinguished.","statement","tier","open","verified")
add("S16","gap","Illogical","All N vs subsequence not distinguished.","jleng01","define","open","verified")
add("S17","issue","Illogical","Set vs multiset not stated.","statement","define","open","verified")
add("S18","gap","Illogical","Asymptotic formula vs order of magnitude conflated.","statement","tier","open","verified")
add("S19","hole","Illogical","r definition d>0 vs d!=0 needs audit.","FormalConjecturesUtil","audit","open","reported")
add("S20","blindspot","Illogical","No formal definition of non-trivial.","formal","define","open","verified")
add("S21","bug","Illogical","maxCard 0 N = N; IsAPOfLengthFree s 0 always true; degenerate k.","Opus142Vacuity.lean","add 3<=k","open","proof-checked")
add("S22","issue","Illogical","Existential reading is trivially true: exists f, r ~ f.","Opus142Vacuity.lean","non-triviality","open","proof-checked")

# Bounds & frontier
add("B01","error","Everything","'r_3 ~ N/log N' not known; upper vs lower conflated.","bound zoo","correct statement","open","verified")
add("B02","gap","Everything","No explicit constants in Raghavan/KM/BS/LSS/OpenAI.","papers","extract","open","reported")
add("B03","issue","Everything","1/9 frontier outdated; Raghavan 1/6.","FRONTIER","update","open","verified")
add("B04","conflict","Psycho","OpenAI paper's all-k claim vs Lean weaker bound.","OpenAI docs 159; audit","statement fidelity","open","reported")
add("B05","gap","Everything","k=4 gap; k>=5 gap; no uniform-in-k bound.","bound zoo","shapes","open","verified")
add("B06","concern","Psycho","198-page AI paper unreviewed; seven seats no fatal gap but ~40 notes.","erdosproblemaday/day/3","referee","open","reported")
add('B07', 'blindspot', 'Weird', 'Lower-bound constant 2.667 not optimal; no systematic optimization. Update 2026-12-01 (Lane E, LE02): systematic optimization now exists: 555tery (B050, 2.219010) and the Elsholtz-Roth tower of reducible sets (ERB01-ERB04, reported) lower the base-2 constant from 2.667 to below 2.60685 (natural 2.17035). Optimality of any constant remains open.', 'Kalai 2024', 'search', 'open', 'reported')
add("B08","gap","All","Staircase not stated as conjecture.","Hunter comment","state O-C1","open","conjecture")
add("B09","dilemma","Irrational","Behrend-optimal vs log-power vs intermediate; field split.","2009 poll; Kalai 2024","belief market","open","reported")
add("B10","issue","Creepy","Exact values stop at 211/142/115/147; hard pocket 212.","OEIS","extend","open","verified")
add("B11","gap","All","No uniform-in-k bound.","LSS/OpenAI","check","open","reported")
add("B12","gap","Everything","Raghavan constant not explicit.","arXiv 2603.27045","extract","open","reported")
add("B13","issue","Everything","LSS c_k range unclear.","LSS24","check","open","reported")
add("B14","gap","Everything","Green-Tao c not explicit.","GT17","check","open","reported")
add("B15","gap","Everything","Gowers c_k not explicit.","Gowers 2001","check","open","reported")
add("B16","issue","Everything","Roth/Szemeredi constants historical.","history","check","open","reported")
add("B17","gap","Opposite","r_k/r_{k+1}->0 open.","erdosproblems","program","open","verified")
add("B18","gap","Everything","Order of magnitude open.","erdosproblems","tier","open","verified")
add("B19","concern","Unknown","Bound zoo may be stale; 2026 moves fast.","sources","living survey","open","reported")
add("B20","blindspot","Everything","No k>=4 lower bound beating r_3.","literature","search","open","reported")
add("B21","issue","Irrational","Behrend constant normalization base-2 vs natural.","Kalai","standardize","open","reported")
add("B22","gap","Everything","No conversion table.","atlas","add","fixed","derived")
add("B23","error","Nonsense","'Behrend is N^{1-o(1)}' misread as density.","myths","clarify","open","verified")
add("B24","gap","Everything","No asymptotic for constant c_k.","O-C1","program","open","conjecture")
add("B25","blindspot","Anything","No comparison to cap set exponent.","portal","table","fixed","derived")
add("B26","error","Everything","Prior dossier's 1/9 is superseded by Raghavan 1/6.","FRONTIER","correct","fixed","verified")
add("B27","gap","Everything","Kıral claim unverified; AI-generated.","Zenodo 24643030","verify","open","unverified")
add("B28","conflict","Psycho","OpenAI k=3 exponent not improved; paper claims all k.","FRONTIER","scope","open","reported")
add("B29","gap","Illogical","G_3 window: 1/6 <= liminf <= limsup <= 1/2.","ATLAS s1","formalize","open","derived")
add("B30","issue","Everything","Four targets conflated: exponent, constant, multiplicative, relative.","ATLAS s1","discipline","open","derived")

# D-flow
add("D01","gap","Distorted","Raff-Zeilberger historical table ended at D=13 (k=3), D=6 (k=4), D=5 (k=5).","Raff-Zeilberger; ASB09","retain historical coverage","fixed","verified")
add("D02","blindspot","Weird","beta_3(12)=56/177; 177-cycle unique; period 19 reoptimization; 2/3363 drop.","finite_range","analyze","open","verified")
add("D03","gap","Unknown","Historical D=19 gap 8/27 <= alpha <= 875/2774 closed at the lower endpoint.","codex README; neon4-dossier/lab/results/beta_exact_rust.jsonl; lab/neon_plateau_replay/README.md","exact plateau through D=26","fixed","computer-assisted")
add("D04","blindspot","Weird","54/202 lattice; 13 minimal sufficient; 19 maximal insufficient; same density, different constraints.","constraint_cores","dedupe case","open","verified")
add("D05","gap","Unknown","Slow variation of beta or delta open; cleanest route.","SCALE_COMPARISON","prove/test","open","derived")
add("D06","gap","Distorted","Sandwich 1 <= delta(L_D)/beta(D) <= 1+D/L_D < k/(k-1).","SCALE_COMPARISON","use","open","derived")
add("D07","gap","Distorted","delta(L_D)/beta(D)->1 outside log-density-zero set.","SCALE_COMPARISON","control exceptions","open","derived")
add("D08","gap","Unknown","Pointwise control of exceptional cutoffs open.","SCALE_COMPARISON","program","open","derived")
add("D09","blindspot","Weird","Density 4/9 plateau D=4..8; 56/177 at 12; 6/19 at 13; period jumps.","Raff-Zeilberger","explain","open","verified")
add("D10","problem","All","Conjecture D1: log(1/beta_k(D)) = (c_k+o(1))(log D)^{1/ceil(log2 k)}.","ATLAS s3","test","open","conjecture")
add("D11","gap","Distorted","Finite-range table stopped at D=13; now beta_3(14)=beta_3(15)=beta_3(16)=6/19 with full certificates (period-19 word 0000000101001100101, first new step 19).","lab/out/beta3_D14..16.json","extend to D=17..20","fixed","computer-assisted")
add("D12","blindspot","Meta","State-space identity |states(beta_3(D))| = I_3(2D) verified for D=1..16 by two independent implementations (codex automaton vs DFS counting; Neon4 matches at N<=24).","lab/out/results.json state_identity","state as a theorem in Lean","fixed","computer-assisted")
add("D13","hole","Unknown","Entropy bridge ratio log2 I_3/r_3 fluctuates 1.60-1.78 over N=20..32 with no trend to 1; the all-N sharp ratio is open.","lab/out/entropy.json","extend to N=60","open","computer-assisted")
add("D14","concern","Distorted","Slow-variation ratios beta(2D)/beta(D) ~ 27/38 = 0.711 at D=7,8; far from 1; slow variation untestable at this scale.","lab/out/results.json slow_variation","larger D or a proof","open","computer-assisted")
add("D15","concern","Distorted","Automaton state growth ~1.44x per D (I_3(2D) growth); D=17..20 needs ~3.6M-10M states; pure Python infeasible beyond ~D=18.","CROSS_MODEL R5","compiled max-plus","open","derived")
add("D16","issue","Unknown","D=19 bounded-period check found no improvement through period 68. Neon later obtained the unrestricted upper bound.","period19.py; cross_model_audit; ASB09","preserve both scopes","accepted","computer-assisted")
add("D17","blindspot","Meta","Corollary: the D-flow decay rate is locked to the N-flow (|log(1/beta(D)) - G_3(L_D)| <= log(k/(k-1))); the D-flow's independent value is the certificate structure, not the exponent.","ATLAS s3.5","state precisely","open","derived")

# Methods
add("M01","gap","Weird","Polynomial method fails over Z; carry obstruction.","cap set","digital method","open","reported")
add("M02","blindspot","Anything","No finite-field -> integer transfer theorem.","Kalai","compression","open","reported")
add("M03","blindspot","Opposite","Convex geometry underexplored; midpoint-free.","Behrend","Brunn-Minkowski","open","derived")
add("M04","error","Nonsense","Random heuristic N^{-2/k} wrong.","folklore","structured models","open","verified")
add("M05","dilemma","Weird","Structure vs randomness unresolved.","KM/BS","inverse theorem","open","reported")
add("M06","gap","Unreasonable","Density-increment loss not optimized; RG beta function unknown.","ATLAS","compute","open","derived")
add("M07","concern","Unreasonable","RG fixed point not computed.","ATLAS","numerics","open","derived")
add("M08","hole","Unknown","LSS constants enormous; no effective finite-N.","LSS24","explicit","open","reported")
add("M09","gap","Opposite","Naive LP linear; strong hierarchy unexplored.","RESEARCH_ROUTES","Lasserre","open","derived")
add("M10","blindspot","Bizarre","Coding/Delsarte unexplored; AP association scheme.","Behrend","scheme","open","derived")
add("M11","gap","Opposite","No discrete Brunn-Minkowski for midpoint.","ATLAS","theorem","open","conjecture")
add("M12","gap","Weird","No SoS degree analysis.","KM","SoS","open","derived")
add("M13","issue","Anything","Containers/flag algebras not tried.","methods","pilot","open","derived")
add("M14","gap","Anything","No quantitative entropy decrement.","ergodic","program","open","derived")
add("M15","blindspot","Weird","No higher-order obstruction search.","U^{s+1}","search","open","derived")
add("M16","gap","Weird","Quadratic vs cubic level sets untested.","Behrend","search","open","conjecture")
add("M17","gap","Weird","No construction search beyond EHPS.","EHPS","optimize","open","derived")
add('M18', 'gap', 'Irrational', 'No constant optimization. Update 2026-12-01 (Lane E, LE02): partly answered by B050 and ERB01-ERB04; no optimality theorem.', '2.667', 'search', 'open', 'derived')
add("M19","concern","Psycho","AI proof search unverified.","OpenAI","audit","open","reported")
add("M20","issue","Illogical","Proof assistants not used for KM.","Lean","formalize","open","derived")
add("M21","gap","Creepy","No certified exact-value pipeline.","Ergezer","DRAT","open","reported")
add("M22","issue","Creepy","SAT hardness not mapped.","hard pocket","map","open","derived")
add("M23","gap","Uncanny Valley","No finite-size scaling of data.","lab","fit","open","derived")
add("M24","blindspot","Opposite","No span asymptotic.","adjunction","S(K)","open","derived")
add("M25","gap","Weird","Greedy/Stanley densities unknown.","OEIS","compute","open","reported")
add("M26","hole","Unreasonable","Countermodel: elementary properties do not force asymptotic.","RESEARCH_ROUTES","no-go","open","derived")
add("M27","gap","Opposite","Saturation dual: smallest saturated >= c sqrt N; ternary N^{log_3 2}.","RESEARCH_ROUTES","bound","open","derived")
add("M28","gap","Anything","Entropy bridge: log I_k = Theta(r_k); sharp ratio log-density-one.","MOR; Pollard-Codex","all-N","open","derived")
add("M29","issue","Illogical","Four targets: exponent, constant, multiplicative, relative.","ATLAS","discipline","open","derived")
add("M30","concern","Distorted","Scale-change cost delta(L_D)/beta(D).","SCALE_COMPARISON","control","open","derived")

# Computation
add("C01","blindspot","Creepy","20-term plateau N=174..193/40.","b-file","analyze","open","verified")
add("C02","concern","Uncanny Valley","Exact density 0.204 at 211 vs Behrend 0.006.","lab","scaling","open","computer-assisted")
add("C03","gap","Opposite","S(K) not tabulated.","A003002","compute","open","derived")
add("C04","hole","Creepy","Certificates not archived.","Ergezer","DRAT/LRAT","open","reported")
add("C05","concern","Creepy","Hard pocket 20/45, 2 T1c.","arXiv 2606.04016","replicate","open","reported")
add("C06","gap","Everything","No benchmark.","atlas","build","open","derived")
add("C07","concern","Creepy","Hard pocket may be solver artifact.","Ergezer","map","open","reported")
add("C08","blindspot","Creepy","Exact lane not asymptotic.","SciNet","tiers","open","reported")
add("C09","gap","Creepy","r_4/r_5/r_6 shallower.","OEIS","extend","open","verified")
add("C10","gap","Weird","Forest fire density unknown.","A229037","compute","open","reported")
add("C11","gap","Creepy","No data for N>211.","OEIS","extend","open","verified")
add("C12","gap","Creepy","No certificates for A003003-A003005.","OEIS","build","open","derived")
add("C13","issue","Everything","b-file licence: OEIS data is CC BY-SA 4.0 (OEIS End-User License Agreement), not CC-BY-NC as first recorded (E28, GR199); attribute and keep share-alike.","OEIS","attribute; NOTICE item 1","fixed","verified")
add("C14","gap","Weird","No visualization of extremal sets.","atlas","figures","open","derived")
add("C15","gap","Bizarre","No phase diagram.","atlas","plot","open","derived")
add("C16","gap","Creepy","No hardness map.","SAT","measure","open","derived")
add("C17","gap","Opposite","No LP dual computation.","lab","solve","open","derived")
add("C18","gap","Unreasonable","No RG iteration.","lab","compute","open","derived")
add("C19","gap","Uncanny Valley","No data collapse.","lab","fit","open","derived")
add("C20","gap","Everything","No benchmark leaderboard.","atlas","build","open","derived")
add("C21","issue","Creepy","43-witness not rechecked.","arXiv","replicate","open","reported")
add("C22","concern","Creepy","44-set may exist at 213+.","SAT","search","open","derived")
add("C23","gap","Illogical","No Lean proof of S(44).","Lean","encode","open","derived")
add("C24","blindspot","Weird","Non-unique extremal sets.","OEIS","enumerate","open","reported")
add("C25","gap","Creepy","No count of extremal sets.","lab","enumerate","open","derived")
add("C26","concern","Creepy","Two-limit Salem-Spencer count: 1 vs 1.2915 at 3^j and 2*3^j.","lab E6","no-constant","open","computer-assisted")
add("C27","concern","Uncanny Valley","Behrend normalized constant 2.45-10.97; 22 local maxima.","lab E8","fit","open","computer-assisted")
add("C28","gap","Creepy","r3/r4 0.569 at 142; r4/r5 0.746; r5/r6 0.870.","lab E7","asymptotic?","open","computer-assisted")

# Meta / sociology
add("X01","concern","Psycho","AI-proof ecosystem trust crisis.","Bloom","provenance","open","reported")
add("X02","conflict","Psycho","#3 open/Lean.","teorth","split","open","verified")
add("X03","blindspot","Psycho","Hostile seats not peer review.","audit","calibrate","open","reported")
add("X04","issue","Psycho","Lean weaker than paper.","docs 159","audit","open","reported")
add("X05","dilemma","Irrational","Prize mismatch.","prize","tiers","open","derived")
add("X06","concern","Nonsense","Public myths.","atlas","myth-busting","open","derived")
add("X07","blindspot","Unreasonable","Method monoculture.","literature","portfolio","open","reported")
add("X08","concern","Psycho","AI slop.","OpenAI","ladder","open","reported")
add("X09","issue","Everything","0thernes standards.","build-standard","ledger","open","verified")
add("X10","dilemma","Meta","Multi-model duplication.","atlas","seats","open","derived")
add("X11","concern","Psycho","teorth freeze hides status.","README","date","open","verified")
add("X12","concern","Psycho","Palomar not peer review.","Tao","label","open","reported")
add("X13","issue","Psycho","ai.viXra weak venue.","playbook","label","open","reported")
add("X14","conflict","Psycho","Formal vs informal credit.","sociology","rules","open","derived")
add("X15","dilemma","Meta","Open science vs priority.","game","mechanism","open","derived")
add("X16","concern","Psycho","198 pages not human-read.","audit","referee","open","reported")
add("X17","issue","Psycho","1.1M lines not human-read.","audit","review","open","reported")
add("X18","blindspot","Psycho","AI error rate unknown.","audit","measure","open","derived")
add("X19","concern","Psycho","Proof-claim economy.","Bloom","mechanism","open","reported")
add("X20","issue","Strange","0thernes LLC not formed.","playbook","name","open","reported")
add("X21","issue","Everything","License choice. Decided by the owner: Apache-2.0 for the whole repository at v0.4.0 (LICENSE, NOTICE; OI25).","build-standard","Apache-2.0","fixed","derived")
add("X22","gap","Everything","No living survey.","atlas","build","open","derived")
add("X23","gap","Everything","No replication protocol.","build","add","open","derived")
add("X24","concern","Unknown","Source staleness.","sources","dates","open","derived")
add("X25","issue","Meta","Model version drift.","seats","pin","open","derived")
add("X26","dilemma","Unreasonable","Speed vs 10-pass.","build","phases","open","derived")
add("X27","concern","Psycho","AI disclosure.","playbook","label","open","derived")
add("X28","gap","Irrational","No calibration.","market","run","open","derived")
add("X29","gap","Meta","No Shapley credit.","seats","implement","open","derived")
add("X30","blindspot","Meta","Team's own blindspots.","self-audit","matrix","open","derived")
add("X31","error","Strange","Prior dossier's arXiv ID for Bloom-Sisask 1/9 was wrong.","FRONTIER","correct","fixed","verified")
add("X32","error","Nonsense","'Shape pinned down' too strong; window allows no limit.","FRONTIER","correct","fixed","verified")
add("X33","concern","Strange","2026 velocity: Raghavan, Kiral, Pollard-Codex, MOR in months.","FRONTIER","living survey","open","reported")
add("X34","issue","Psycho","Kıral aiXiv 2611.03316 collides with arXiv graphene ID.","FRONTIER","cite Zenodo","open","verified")
add("X35","blindspot","Meta","Cross-model register created: sibling dossiers dedupe-statused (Opus exact to N=152 + A262347; Neon4 I3<=24, nimbers, OGP, LP-nonmonotonic, zero-Mathlib Lean; mcode frontier).","CROSS_MODEL.md","merge audits P14","fixed","verified")
add("X36","concern","Opposite","Neon4 LP dual hierarchy is non-monotonic at N=40: a finer relaxation can give a worse bound; naive dual bounds can mislead.","neon4-dossier lab probe_opposite_duals","hierarchy theory","open","reported")
add("X37","issue","Psycho","MiniMax 3.1 Pro joined the seat roster; mcode-lab white paper and frontier classification pending canonical merge.","seats/PROVENANCE.md","P14 merge","open","reported")

pair_note = "seats/astra-pair-formulas.md"
sparse_note = "seats/astra-sparse-differences.md"
formal_note = "seats/astra-formula-audit.md"
replay_note = "seats/astra-constant-replay.md"
census_note = "lab/astra_sparse/README.md"
add("AS01","problem","Opposite","Every prime k has exact two-step densities and a unique primitive minimizing pair {1,k}.",pair_note,"composite case split","accepted","derived")
add("AS02","conflict","Weird","Consecutive steps always minimize at fixed cardinality is false already for triples and two steps.",pair_note,"retain counterexample {1,3}","refuted","derived")
add("AS03","gap","Everything","For arbitrary s forbidden steps the worst density is within a factor 4-2/s of r_k(s)/s.",sparse_note+" A1","relative ratio unknown","accepted","derived")
add("AS04","problem","Distorted","Constant-factor sparse forcing for triples requires log(s) at least of order (log N/log log N)^(1/3).",sparse_note+" A2","upper construction for minimal core size","accepted","derived")
add("AS05","issue","Opposite","Three-step minimax is 1/2, uniquely attained by dilations of {1,2,3}.",sparse_note+" A4; Kravitz Corollary 5.3","source-matched transfer","accepted","derived")
add("AS06","concern","Unknown","Four-step minimax and uniqueness use Yi-Gill-Bu's external spectrum classification.",sparse_note+" A5; arXiv:2610.40694v1","external computation not locally replayed","accepted","paper-only")
add("AS07","blindspot","Unknown","Five-step global minimax remains between 1/3 and 16/37.",sparse_note+" A6","unbounded step lists","open","derived")
add("AS08","issue","All","All cardinality minima and ties in [9] certified; unique size-five minimizer {1,2,3,4,9}.",census_note+"; census.json","retain finite scope","accepted","computer-assisted")
add("AS09","error","Illogical","The historical k=3 finite log-power hypothesis contradicts Raghavan Theorem 1.4.",formal_note+"; HYPOTHESES.md T2","keep refuted hypothesis","refuted","derived")
add("AS10","error","Distorted","Bounded multiplicative error needs additive O(1) in the deficit; ratio one needs additive o(1).",formal_note,"correct target tables","fixed","derived")
add("AS11","error","Illogical","Equivalence itself permits eventual zeros. A positive target forces an equivalent candidate to be eventually positive.",formal_note+"; lab/sparse_formal/FormulaAudit.lean","distinguish quotient test","fixed","proof-checked")
add("AS12","conflict","Unknown","A later source revision of 555tery's three-term coefficient improvement passes the local Lean replay.",replay_note+" FC1-FC2","retain historical failed upload","accepted","proof-checked")
add("AS13","bug","Creepy","The proposed mask {0,1,4,5} mod 7 contains the step-three triple (1,4,0).","lab/sparse_formal/LocalWindows.lean: rejectedMask","use {0,2,3,5}","refuted","proof-checked")
add("AS14","dilemma","Strange","Prime and composite progression lengths have different worst two-step families already at k=4.",pair_note,"general composite formula open","accepted","derived")
add("AS15","hole","All","The literature search did not establish historical priority for the exact pair and minimax formulations.",sparse_note+"; Landman 1999","credit proved inputs and existing finite computations","unknown","unverified")
add("AS16","problem","Opposite","Every odd prime p gives a composite length p+1 with two-step minimum (p-1)/p.",pair_note,"remaining composite lengths","accepted","derived")
add("AS17","issue","Strange","Exactly {1,2}, {1,3}, {1,4} up to dilation attain the six-term two-step minimum 4/5.","lab/sparse_formal/verify_k6_pairs.py; "+pair_note,"179 primitive pairs plus the large-step proof","accepted","computer-assisted")

add("AS18","issue","Weird","Cutoff 19 has exactly 81 maximizing periodic orbits up to shift, all of least period 27 and all ternary.","lab/astra_step27/README.md","retain all maximizing witnesses","accepted","computer-assisted")
add("AS19","gap","Unknown","Cutoff 27 has beta_3([27]) = 2/7 exactly, strictly below the 8/27 plateau. The earlier interval 2/7 <= beta_3([27]) <= 517/1746 is closed by the strict-prefix upper bound.",sparse_note+" A7; lab/astra_cyclic27/README.md","the exact value is proved; classify the two orbits (AX06)","fixed","computer-assisted")


# Grok seat (GR = seat R ids; merge 2026-11-30 against ea0e96d). Append-only; see seats/MERGE_LOG.md.
add('GR01','error','Unknown',"HYPOTHESES T2 (r_3 is log-power, theta~1 / N/(log N)^theta) is refuted for k=3: Kelley-Meka gives r_3 = o(N/(log N)^C) for every C (erdosproblems #140 marked proved, Lean). It is also refuted for every k>=4 by the kernel-checked OpenAI QuantitativeDensityBound exp(-c(loglog N)^{1+eta}), which beats every power of log (k>=4 part: reported - the Lean artifact was read for statement fidelity but not rebuilt here; the row label 'verified' covers the k=3 part only). T2 must be status=refuted, never deleted.",'seat R01 (seats/grok-report.md); HYPOTHESES.md T2; fetch/problems.yaml (#140); fetch/oai_model.lean; lab/g6_formula_screen.json (N/log N, N/(log N)^100 refuted) (overlaps B09, B28); main AS09 and seats/CONFLICTS.tsv C05 already refute T2 via Raghavan Thm 1.4 (unrefereed); this row adds the unconditional Kelley-Meka refutation and the k>=4 Lean refutation','mark T2 refuted in HYPOTHESES/FINDINGS; keep the row','refuted','verified')
add('GR02','error','Unknown',"B09 / the 'expert poll 2009' framing (log-power vs Behrend) is stale: half of that dichotomy (log-power) was eliminated in 2023 (Kelley-Meka). Presenting it as a live two-horse race misleads.",'seat R02 (seats/grok-report.md); FINDINGS.tsv B09; arXiv 2302.05537 abstract; problems.yaml #140 (overlaps B09)','rewrite B09 as historical','open','verified')
add('GR03','error','Distorted',"The atlas/AGENTS/CONFLICTS C01 call the OpenAI Lean bound 'weaker' without saying weaker than what. exp(-c(loglog N)^{1+eta}) is weaker than the paper's exp(-c(log N)^eps) but STRONGER than Green-Tao k=4 ((log N)^{-c} = exp(-c loglog N)) and than Leng-Sah-Sawhney k>=5 (exp(-(loglog N)^{c_k}), c_k<1). If the Lean artifact is sound, it is the best kernel-checked k>=4 bound and improves the human-refereed k>=4 frontier in strength class.",'seat R03 (seats/grok-report.md); fetch/oai_model.lean (sha256 35a9de98..101e); BOUND_ZOO B011-B014; seats/CONFLICTS.tsv C01 (overlaps B04, B28, FO04, CONFLICTS C01)','state the strength lattice explicitly: paper-only > Lean(kernel) > LSS > GT','open','derived')
add('GR04','error','Everything',"Sanders' 3-AP bound is N (loglog N)^6/log N (exponent 6 on loglog), not ^5 as in BOUND_ZOO B006 / ATLAS 4.1. Kelley-Meka's own introduction quotes Sanders as (loglog N)^6; Bloom 2016 gives (loglog N)^4.",'seat R04 (seats/grok-report.md); BOUND_ZOO.csv B006; arXiv 2302.05537 intro; arXiv 1405.5800 abstract (overlaps B006; rn/02)','fix B006 exponent; already noted in research notes rn/02','open','verified')
add('GR05','error','Distorted','PORTALS/BOUND_ZOO B035 write R(3,k) ~ k^2/log k as if the constant were known. Current: (1/2+o(1)) k^2/log k <= R(3,k) <= (1+o(1)) k^2/log k (Hefty-Horn-King-Pfender 2025 lower; Shearer upper). The constant is open within factor 2.','seat R05 (seats/grok-report.md); arXiv 2510.19718 abstract; BOUND_ZOO B035 (overlaps B035)','replace ~ by Theta with both constants','open','verified')
add('GR06','error','Distorted',"B038 says W(2,k) has 'exponential bounds' (label verified, source 'classical'). The best general upper bound is Gowers' W(r,k) <= 2^2^(r^2^2^(k+9)) (tower-type, no exponential upper bound known); lower bounds are of order 2^k/k (Berlekamp W(2,p+1) >= p 2^p). Calling both 'exponential' hides a tower gap; 'verified' with source 'classical' violates the provenance rule.",'seat R06 (seats/grok-report.md); BOUND_ZOO.csv B038; fetch/vdw.pdf (OpenAI vdW manuscript intro cites Gowers) (overlaps B038)','fix B038 shape','open','reported')
add('GR07','error','Distorted',"Cap-set record '2.2^n' (B032) is stale: Tao's optimization-problems page lists 2.2202 (Romera-Paredes et al. 2024 FunSearch), then later records 2.2292 (Lu, arXiv 2611.30110) and 2.2296 (LaVerdi, starred/unrefereed). 'Edell' should be 'Edel'.",'seat R07 (seats/grok-report.md); BOUND_ZOO B032; MYTHS M10; fetch/optprob.html (fetched 2026-11-29 PT) (overlaps B032, M10)','update B032; flag 2.2296 as reported','open','reported')
add('GR08','error','Distorted','B040 lists Kakeya as open. Kakeya in R^3 was resolved by Wang-Zahl (arXiv 2502.17655, 2025: every Kakeya set in R^3 has Minkowski and Hausdorff dimension 3). Open only for n>=4.','seat R08 (seats/grok-report.md); arXiv 2502.17655 abstract; BOUND_ZOO B040 (overlaps B040)','restrict B040 to n>=4','open','verified')
add('GR09','error','Distorted',"B039 credits density Hales-Jewett to 'Polymath 2016, Annals 2017'. DHJ was proved by Furstenberg-Katznelson (1991, ergodic); the Polymath combinatorial proof is Annals of Math. 175 (2012). Both date fields are wrong.",'seat R09 (seats/grok-report.md); BOUND_ZOO B039 (overlaps B039)','fix attribution','open','reported')
add('GR10','issue','Distorted',"B037 says 'exponent open' for planar distinct distances, while its own bounds Omega(N/log N) <= D(N) <= O(N/sqrt(log N)) show the exponent is 1 (Guth-Katz, Annals 2015); only the log power is open.",'seat R10 (seats/grok-report.md); BOUND_ZOO B037 (overlaps B037)','fix status','open','reported')
add('GR11','error','Everything',"Raghavan's 1/6 bound is dated May 2026 in parts of the atlas. arXiv 2603.27045 v1 is 27 Mar 2026 and already contains exponent 1/6; v2 1 May, v3 15 May. Date by v1.",'seat R11 (seats/grok-report.md); fetch/raghavan_abs.html (submission history) (overlaps B03, B001)',"use 'Mar 2026 (v1); v3 May 2026'",'open','verified')
add('GR12','concern','Unknown',"Kiral's AI-generated note (Zenodo, record created 2026-11-29 05:31 UTC = 2026-11-28 21:31 PT) asserts Raghavan v3 Theorem 4.9 is literally false as printed. I checked its counterexample by hand against the v3 text: A=M=L={0}, S={s}, k=1 gives g=1_{0}, and the translate-difference norm is 1, not small. This is a statement-level defect (likely a missing hypothesis), not evidence that the 1/6 exponent fails; Kiral also proposes a repaired Holder lifting lemma (Raghavan Lemma 4.4).",'seat R12 (seats/grok-report.md); fetch/kiral.pdf (sha256 79ff82a8..a972a) Remark 4.6; arXiv 2603.27045v3 Thm 4.9 (overlaps S28, B03)',"ask Raghavan / referee; keep Thm 1.4 at 'reported' until a human digest",'open','derived')
add('GR13','conflict','Meta',"Status conflict: Raghavan's 1/6 is 'verified' in FINDINGS B03 but 'reported' in BOUND_ZOO B001. Unrefereed arXiv, with an alleged statement-level defect (R12): the lower label wins (MERGE_PROTOCOL 3).",'seat R13 (seats/grok-report.md); FINDINGS.tsv B03; BOUND_ZOO.csv B001 (overlaps B03, B001)','set both to reported (or paper-only); conflict row CP01','open','verified')
add('GR14','gap','Distorted',"Missing source: Sabatini, arXiv 2611.14464 (finite groups / 3-AP-free analogues) which quotes the 'common belief' that Behrend's construction is the right order. Relevant to the 'belief vs evidence' audit and MYTHS.",'seat R14 (seats/grok-report.md); arXiv 2611.14464 abstract (fetched 2026-11-29 PT)','add to SOURCES as tier P, label reported','open','reported')
add('GR15','gap','Distorted',"Raghavan Theorem 1.5 gives the F_q^n analogue with exponent 1/5; the atlas only tracks the integer 1/6. The integer/finite-field exponent gap (1/6 vs 1/5) is a real data point for the 'distorted' lens.",'seat R15 (seats/grok-report.md); arXiv 2603.27045 Thm 1.5 (overlaps rn/02)','add BOUND_ZOO row','open','reported')
add('GR16','issue','Distorted',"Cao (arXiv 2609.31798) w(3,k) >= k^{Omega(log k)}; the abstract-level upper bound exp(O((log k)^6 (loglog k)^6)) is weaker than the paper's Theorem 1.4, exp(O((log k)^6 loglog k)). Research notes rn/07 copy the abstract form.",'seat R16 (seats/grok-report.md); arXiv 2609.31798 abstract and Thm 1.4 (overlaps rn/07)','cite theorem form','open','reported')
add('GR17','gap','Opposite','vdW duality is a true theorem-level mirror, not a metaphor: the 3-AP density window log G/loglog N in [1/6,1/2] corresponds to log w(3,k)/log k between 2 (Cao lower, k^{Omega(log k)}) and 6 (+loglog), and multicolour log W_r(3) lies between (log r)^2 and (log r)^6 loglog r. A sharper r_3 bound transfers directly; the atlas does not track this dual window.','seat R17 (seats/grok-report.md); arXiv 2609.31798; arXiv 2603.27045; rn/07 (overlaps rn/07, PORTALS vdW row)','add a DUAL row to ZONES/PORTALS with type=theorem','open','derived')
add('GR18','gap','Distorted',"Corners (2D analogue) quantitative frontier missing: Jaber-Liu-Lovett-Ostuni-Sawhney arXiv 2504.07006 quasipolynomial corner bounds. Relevant as the nearest 'multidimensional Kelley-Meka' analogue.",'seat R18 (seats/grok-report.md); arXiv 2504.07006 abstract','add PORTALS/BOUND_ZOO row','open','reported')
add('GR19','gap','Meta',"#139 is marked proved (Lean) 2026-08-23 and #140 proved (Lean) 2026-08-24 on teorth/erdosproblems, but #140 carries formalized: no; the LeanGenius version is axiomatized, the plby/lean-proofs version is the cited one. The atlas treats '#140 proved' as one fact. Update: formalized: no is correct by teorth's schema (see GR20, refuted); the Lean proof is plby/lean-proofs src/latest/ErdosProblems/Erdos140.lean theorem erdos_140 (commit 8822f7dd), with no formal_status url recorded in problems.yaml.",'seat R19 (seats/grok-report.md); fetch/problems.yaml (overlaps S04)','record which artifact, axioms used','open','verified')
add('GR20','issue','Meta','SELF-REFUTED (kept): seat claim that teorth problems.yaml #140 (formal_status Lean, formalized no) is a data inconsistency. Per teorth CONTRIBUTING.md the fields are independent: formal_status tracks a formalized SOLUTION, formalized tracks whether the STATEMENT is in google-deepmind/formal-conjectures (autogenerated), and FC has no ErdosProblems/140.lean (404 on 2026-11-30 PT). 18 problems share this combination. S04 already records the distinction.','seat R20 (seats/grok-report.md); fetch/problems.yaml #140 entry (overlaps S04); teorth/erdosproblems@9ccd48d CONTRIBUTING.md formal_status/formalized definitions; /workspace/erdos142/upstream_teorth140.md','none upstream; optional url PR only','refuted','verified')
add('GR21','bug','Meta',"Id namespace collision: 'C01..C08' are used simultaneously by seats/CONFLICTS.tsv, by FINDINGS.tsv (C01..C28, computation rows) and by neon4-dossier/CLAIMS.md (C01..C15). 'C04' means three different things. Breaks the fingerprint dedupe pass.",'seat R21 (seats/grok-report.md); seats/CONFLICTS.tsv; FINDINGS.tsv; neon4-dossier/CLAIMS.md','prefix conflicts as K or X-CONF; this seat uses CP for proposals','open','verified')
add('GR22','error','Everything',"mcode-lab/WHITE_PAPER_Erdos142.md layer table: L2 credits 'r_k = o(N/log N), all k' to Bloom-Sisask (they did k=3 only; k=4 is Green-Tao, k>=5 Leng-Sah-Sawhney); L3 (line 65) claims 'r_k <= N exp(-c (log N)^{1/9})-type bounds, all k: Proved - Kelley-Meka, Bloom-Sisask, Leng-Sah-Sawhney' - false for every k>=4 (no human-refereed stretched-exponential bound exists; only the paper-only OpenAI claim) and stale for k=3 (1/6).",'seat R22 (seats/grok-report.md); mcode-lab/WHITE_PAPER_Erdos142.md lines 64-65; BOUND_ZOO B011-B014 (overlaps B03, R03)','correct the rows','open','verified')
add('GR24','error','Strange',"'Two-limit Salem-Spencer count: 1 vs 1.2915 at 3^j and 2*3^j' (FINDINGS C26; FO12 'two exact subsequential limits', label verified; repo test test_salem_spencer_two_limits) reads correct subsequence values as the whole picture. For the base-3 {0,1}-digit set, the limit points of A(N)/N^{log_3 2} fill the WHOLE interval [1, 2^{log_3 2}] = [1, 1.548563]. The limsup 1.548563 is attained along N=(3^{j+1}+1)/2 (Neon C14 is right; 16.6% above 1.2915). 1.2915 = 2^{1-log_3 2} is one interior limit point. G5 computation: min ratio 1, max 1.5485624 at N=(3^14+1)/2, consecutive-N step <= 1.2e-4, so every point of the interval is approached.",'seat R24 (seats/grok-report.md); lab/g5_salem_spencer_limitset.json; repo lab/tests/test_lab.py lines 84-89; neon4 CLAIMS C14; opus-report FO12 (overlaps C26, N1, FO12, neon C14)',"rename to 'subsequence values'; add limsup and limit-set test; FO12 label to computer-assisted",'open','computer-assisted')
add('GR25','error','Nothing',"The 'random heuristic ~0.003 at N=211' figure (AGENTS.md line 124) matches no formula. First-moment alteration for 3-APs gives density of order N^{-1/2} (generally N^{-1/(k-1)}); at N=211 it gives 0.0489 (p=0.0978, 11025 APs); N^{-1/2}=0.0688; N^{-2/3}=0.0282; the Behrend formula 0.00588; exact r_3(211)/211=0.2038. M04 already records that N^{-2/k} is wrong; this row supplies the correct exponent and replaces the number.",'seat R25 (seats/grok-report.md); lab/g1_consistency.json (heuristic block); AGENTS.md; MYTHS M04, M11 (overlaps M04, M11)','replace 0.003 and the exponent','open','computer-assisted')
add('GR26','error','Illogical',"D1 (D-flow asymptotics) and O-C1 (N-flow asymptotics) are logically equivalent by the sandwich beta_k(D) <= delta(L_D) <= (1+D/L_D) beta_k(D), L_D=(k-1)D+1, alone; the extra hypothesis D2 is not needed. So D-flow numerics cannot be independent evidence for an N-flow conjecture: the 'evidence' is circular (rn/09:427 notes the sandwich but not the equivalence consequence).",'seat R26 (seats/grok-report.md); ATLAS 3.x; FINDINGS D05, D10; lab/g1_consistency.json (all 24 beta entries satisfy the sandwich) (overlaps D05, D10, rn/09)','merge D1 into O-C1 as a reformulation','open','derived')
add('GR27','gap','Illogical',"Consequence of R26: the D-flow inherits the window: theta_D := liminf/limsup of log log(1/beta_3(D))/log log D lies in [1/6,1/2] (Raghavan/EHPS transfer through the sandwich since L_D ~ 2D). The ATLAS 3.4 scenario 'D-flow log-power (T2)' is impossible.",'seat R27 (seats/grok-report.md); sandwich + R01 (overlaps D05, R01)','delete the T2 scenario or mark refuted','open','derived')
add('GR28','error','Meta','25 FINDINGS rows use classes outside the ten-class whitelist: B29(derived) D02(weird) D04(insight) D06(derived) D07(derived) D09(weird) D10(conjecture) M03(weird) M04(nonsense) M10(weird) M16(weird) M25(weird) M26(derived) M27(derived) M28(derived) M29(derived) M30(derived) C01(creepy) C02(creepy) C10(weird) C24(weird) C26(creepy) C27(creepy) C28(creepy) X06(nonsense). Zones were written into the class column.','seat R28 (seats/grok-report.md); FINDINGS.tsv column 2 (awk scan); AGENTS.md hard rule; resolved in main by 830c244 (all 25 rows reclassified); kept for provenance','fix at the source (scripts/gen_tables.py), not by hand','fixed','verified')
add('GR29','error','Meta',"Labels outside the nine: 'computed' in FINDINGS C02, C26, C27, C28 and BOUND_ZOO B025-B027; 'mixed' in BOUND_ZOO B029. Should be computer-assisted (or verified if certificate-checked).",'seat R29 (seats/grok-report.md); FINDINGS.tsv; BOUND_ZOO.csv; resolved in main by 830c244 (computer-assisted; B029 relabelled); kept for provenance','relabel','fixed','verified')
add('GR30','error','Nothing',"S03/F03 propose adding 'eventually nonzero' to the formal statement. Redundant: Mathlib IsEquivalent u~v means (u-v)=o(v); since r_k(N)>=1 for N>=1, u~v already forces v eventually nonzero (if v=0 frequently then u-v=u>=1 is not o(0)). This also disposes of S13.",'seat R30 (seats/grok-report.md); fetch/fc142.lean; Mathlib Asymptotics.IsEquivalent definition (overlaps S03, F03, S13); main AS11 (proof-checked, lab/sparse_formal/FormulaAudit.lean) proves the positive-target fact; this row adds the consequence that S03 and S13 can be closed','confirm with a 5-line Lean lemma (no Lean on box)','open','derived')
add('GR31','issue','Distorted','S06/S19/F07 treat d>0 vs d!=0 in IsAPOfLengthWith as substantive. For subsets of N or Z the AP set is symmetric under d -> -d (reverse the progression), so the extremal numbers coincide; the distinction only matters in torsion/cyclic groups (Neon C08).','seat R31 (seats/grok-report.md); fetch/apbasic.lean (d : N, card = l); neon4 C08 (overlaps S06, S19, F07, neon C08)','downgrade to convention note','open','derived')
add('GR32','error','Meta','S01/F01 flag a statement bug that is now harmless; the real formal bug was historical: from ~#7327 (2026-10-14) to c55b4a3 (2026-11-23, PR #7990) erdos_142 was a FOR-ALL-k statement with ONE answer function, which is false (no single F works for all k). FORMALIZATION.md does not date this window.','seat R32 (seats/grok-report.md); fetch/fc142.lean history; rn/08a (issue #7590) (overlaps S01, F01, rn/08a)','add dated history to FORMALIZATION','open','verified')
add('GR33','issue','Meta','The atlas pins upstream at b33be91, which is a 0thernes FORK commit (touches CatalyticRegisterPrograms.lean; 2 ahead / 52 behind upstream; merge-base f606af1 2026-11-27). Upstream main was d0fda09 on 2026-11-29. Pinning to a fork commit silently mixes unrelated changes.','seat R33 (seats/grok-report.md); GitHub compare (fetched 2026-11-29 PT) (overlaps FO02)','pin to upstream SHA','open','verified')
add('GR34','blindspot','Uncanny Valley','Checked the classic fake-formalization trap in OpenAI Model.lean (Real.rpow of negative base / log log N <= 0 for small N): the predicate requires d>0, N>=3 and log log N > 0, so the rpow is applied to positive arguments. Clean on this axis (negative result, kept).','seat R34 (seats/grok-report.md); fetch/oai_model.lean','none; record as checked','accepted','verified')
add('GR35','conflict','Meta','SOURCES tier vs AI provenance: AI-generated items are labelled (SOURCES line 57) but tiers are inconsistent: OpenAI S21/S22 tier P (primary), Pollard-Codex S26 tier S, Kiral S28 tier W. Same provenance class, three tiers; the criterion is undocumented.','seat R35 (seats/grok-report.md); SOURCES.md rows S21, S22, S26, S28 and line 57; MERGE_PROTOCOL 5','apply tier rule','open','verified')
add('GR36','conflict','Meta','Standards conflict: the DEFENSIBLE playbook (sec 8-9) uses a six-class taxonomy and tags kernel-checked/certificate-checked/paper proof/numerical/conjecture; AGENTS mandates ten classes and nine labels. No crosswalk exists.','seat R36 (seats/grok-report.md); standards/DEFENSIBLE...PLAYBOOK.md sec 8-9; AGENTS.md','add crosswalk table (this dossier WHITE_PAPER sec 2)','open','verified')
add('GR37','issue','Meta',"MERGE_PROTOCOL says 'ten passes' but lists nine; says 'Four Seats' while seven+ seats exist; has no R prefix; and its conflict column order (claim_a, claim_b, type, resolution, status) differs from the actual CONFLICTS.tsv header (id, claim_a, claim_b, type, status, resolution).",'seat R37 (seats/grok-report.md); seats/MERGE_PROTOCOL.md; seats/CONFLICTS.tsv header','fix protocol text','open','verified')
add('GR38','concern','Psycho',"Incentive conflict: per-seat point schemes (astra/fable/glm: +3 per bug/hole found, 0 for 'I don't know') reward splitting one defect into several thin rows and disfavour merging, while MERGE_PROTOCOL sec 4 promises Shapley-style marginal credit. Under per-row points the dominant strategy is duplication; dedupe then fights the scoring.",'seat R38 (seats/grok-report.md); seats/astra.md, fable.md, glm.md Scoring; MERGE_PROTOCOL 4','score only post-dedupe canonical claims','open','derived')
add('GR39','gap','Unknown',"Certificates: the atlas's exact r_k values (OEIS-sourced and Opus B&B to N=152) had no independent UNSAT certificates. This seat produced DRUP proofs checked by drat-trim: k=3: every N<=77 (SAT witness at r_k(N) re-checked + DRUP UNSAT at r_k(N)+1 VERIFIED by drat-trim, values agree with OEIS A003002); k=4: every N<=67 (SAT witness at r_k(N) re-checked + DRUP UNSAT at r_k(N)+1 VERIFIED by drat-trim, values agree with OEIS A003003); k=5: every N<=102 (SAT witness at r_k(N) re-checked + DRUP UNSAT at r_k(N)+1 VERIFIED by drat-trim, values agree with OEIS A003004); k=6: every N<=80 (SAT witness at r_k(N) re-checked + DRUP UNSAT at r_k(N)+1 VERIFIED by drat-trim, values agree with OEIS A003005). Remaining N are uncertified in-repo (Ergezer releases DRAT/LRAT externally).",'seat R39 (seats/grok-report.md); lab/g2_k*.jsonl (cnf and proof sha256) (overlaps C04, C12, M21)','extend runs on bigger hardware','open','computer-assisted')
add('GR40','blindspot','Opposite',"Supersaturation 'locking' lens (opposite of extremal): m(N,t) = min number of 3-APs in a subset of [N] of size r_3(N)+t. Exact CP-SAT values N=3..36: m(N,1) for N=3..36: 3:1, 4:2, 5:4, 6:2, 7:1, 8:1, 9:2, 10:1, 11:2, 12:1, 13:2, 14:4, 15:3, 16:2, 17:2, 18:1, 19:1, 20:2, 21:1, 22:1, 23:1, 24:2, 25:1, 26:2, 27:1, 28:1, 29:1, 30:3, 31:2, 32:3, 33:3, 34:2, 35:1, 36:3; m(N,2) for N=6..35: 6:6, 7:4, 8:2, 9:4, 10:3, 11:4, 12:3, 13:6, 14:8, 15:7, 16:5, 17:4, 18:4, 19:3, 20:5, 21:4, 22:3, 23:2, 24:4, 25:4, 26:5, 27:4, 28:4, 29:3, 30:5, 31:4, 32:6, 33:5, 34:4, 35:4. N with m(N,1)=1 (some extremal set + one point creates exactly one AP): 3,7,8,10,12,18,19,21,22,23,25,27,28,29,35. Theorem-level reformulation (derived): m(N,1) = min over maximum AP-free S and x not in S of the number of 3-APs through x in S+{x}; so m(N,1)>=2 iff every extremal set is '2-saturated'.",'seat R40 (seats/grok-report.md); lab/g4_supersat_3_80.json','extend; compare with Croot-type supersaturation','open','computer-assisted')
add('GR41','gap','Bizarre','Maker-Breaker k-AP game on [N] (Maker wins by claiming a k-AP): thresholds k=3: Maker-first 5, Breaker-first 10 (reproduces Neon C13); k=4: Maker-first 13 (validated by naive minimax), Breaker-first 17 (not independently validated); k=5: Maker-first threshold > 19 (Maker loses N=16..19; N=20 search killed at 1.6 GB). Thresholds are monotone in N (extra cells never hurt Maker). Positional-game thresholds grow far slower than vdW numbers (W(4)=35, W(5)=178), a Maker advantage the atlas does not track.','seat R41 (seats/grok-report.md); lab/g3_maker_breaker.json; lab/g3b.log; neon4 C13 (overlaps neon C13, rn/08b)','validate 17; push k=5','open','computer-assisted')
add('GR42','hole','Meta',"No regression test for table consistency: repo lab/tests has no subadditivity, increment-in-{0,1}, k-monotonicity or sandwich test, and does have a test (test_salem_spencer_two_limits) encoding an error (R24). This seat's g1 checks found 0 violations across OEIS A003002-A003005 and all 24 beta entries.",'seat R42 (seats/grok-report.md); repo lab/tests/test_lab.py; lab/g1_consistency.json (overlaps R24)','add g1 checks to CI','open','verified')
add('GR43', 'blindspot', 'Unusual', "Tao's crowdsourced optimization-constants page has entries for cap sets etc. but no 'Behrend constant' (best c in r_3(N) >= N exp(-c sqrt(log N)), currently 2.220039 natural). Proposing an entry upstream is an owner decision only. Update: the best proved coefficient is now 2 sqrt(ln(250/73)) = 2.219010 (555tery, Lean, B050; unrefereed), improving EHPS 2.220039. Draft upstream text: /workspace/erdos142/upstream_tao.md (owner decision). Update 2026-12-01 (Lane E, LE02): superseded as best by Elsholtz-Roth arXiv:2611.40206v1 (reported, unrefereed, not replayed): C' = C sqrt(ln 2) < 2.17035 in natural logs, C < 2.60685 in base 2 (BOUND_ZOO ERB01-ERB02). 2.219010 (B050) and 2.220039 (B008) are previous constants, not the best.", 'seat R43 (seats/grok-report.md); fetch/optprob.html', 'owner decides', 'open', 'verified')
add('GR44','issue','Bizarre',"PORTALS 'game theory' row is about strategic/economic games, not positional (Maker-Breaker/Hales-Jewett-Erdos-Selfridge) games, which are the actually load-bearing combinatorial-game portal (R41).",'seat R44 (seats/grok-report.md); PORTALS.csv (overlaps R41)','add positional-games row type=theorem','open','derived')
add('GR45','issue','Meta','FINDINGS S07 is classed error but describes two defensible conventions (a disagreement); by AGENTS definitions it is a conflict.','seat R45 (seats/grok-report.md); FINDINGS S07 (overlaps S07)','reclass','open','derived')
add('GR46','concern','Uncanny Valley','Base-rate calibration: the OpenAI preprint listing has 761 entries; at that volume, per-paper human verification is impossible and a single headline claim (exp(-c(log N)^eps) for all k) should stay paper-only until digested. The atlas sometimes cites the headline without the label.','seat R46 (seats/grok-report.md); fetch/openai_preprints.txt (761 entries); fetch/oai_paper.pdf (198 pp, sha256 481eaf77..c59be) (overlaps B04, B28)','label every mention','open','verified')
add('GR47', 'error', 'Unreasonable', "Behrend's 1946 construction shape N exp(-2.3548 sqrt(log N)) (constant 2 sqrt(2 ln 2)) is already REFUTED as an asymptotic formula for r_3: EHPS gives r_3 >= N exp(-(2.220039+o(1)) sqrt(log N)), which is larger by exp(0.13 sqrt(log N)) -> infinity. So 'Behrend is the answer' cannot mean Behrend's formula; at most the exponent 1/2. Since B050 (555tery, proof-checked replay) the best lower-bound coefficient is 2.219010, so the margin is even larger. Update 2026-12-01 (Lane E, LE02): the best reported lower-bound coefficient is now C' < 2.17035 (Elsholtz-Roth, ERB01, reported), so the margin over Behrend's 2.3548 is larger still; 2.219010 (B050) remains the best kernel-checked coefficient.", 'seat R47 (seats/grok-report.md); lab/g6_formula_screen.json; BOUND_ZOO B008', "fix wording in ATLAS 'Behrend optimal' passages", 'open', 'derived')
add('GR48','bug','Uncanny Valley','Fake-proof screen built (g6): candidate F = N exp(-(a L^theta + b log L)), L=log N, is refuted unless theta>=1/6 (Raghavan, if correct), theta>0 (Kelley-Meka), and theta<1/2 or (theta=1/2, a<=2.220039) (EHPS). An earlier draft of the screen used finite-N numerics and wrongly rejected N exp(-(log N)^0.1) under Kelley-Meka: logged as a self-caught bug, fixed by exact asymptotic rules.','seat R48 (seats/grok-report.md); lab/g6_formula_screen.py docstring; json',"use as gate for any 'proof' submission",'fixed','derived')
add('GR49','problem','Meta','Tooling limits on the box: no Lean toolchain (no kernel checks of R30/R31); no make/g++ (CaDiCaL not built natively; pysat bindings used); OEIS b-file fetch flaky (needed a user-agent); no pandoc/weasyprint (PDF via headless Chrome instead); ~2 GB RAM (k=5 Maker-Breaker killed at N=20).','seat R49 (seats/grok-report.md); lab/watchdog.log; lab/README.md','rerun on bigger machine with Lean','open','verified')
add('GR50','issue','Meta',"FORMALIZATION.md (line 121) proposes 'axiom erdos_142.answer_pos : forall k N, 3 <= k -> 0 < erdos_142.answer k N'. Adding a custom axiom about a sorry-defined constant pollutes #print axioms for every downstream proof, and by R30 positivity is already forced eventually by IsEquivalent; the axiom is unnecessary.",'seat R50 (seats/grok-report.md); FORMALIZATION.md line 121; R30 (overlaps S03, S13, R30)','drop the axiom','open','derived')
add('GR51','hole','Nothing',"The formula class is undefined everywhere (Erdos's text, FC 142.lean, atlas): 'asymptotic formula' is vacuous without it (answer := r is a valid filler). FO01 shows this formally; the atlas still lacks ANY proposed class with a test that the known shapes (Behrend-type N exp(-c sqrt log N)) are inside and r itself is outside.",'seat R51 (seats/grok-report.md); fetch/fc142.lean (answer := sorry); FO01 (overlaps FO01, S-rows)','define a class (e.g. Hardy L-functions / exp-log terms) and test membership','open','derived')
add('GR52','hole','Strange',"The k>=65 separation (r_3 = o(r_k), i.e. r_3/r_k -> 0, via Rankin r_k >= N exp(-c (log N)^{1/s}), s = ceil(log2 k)) depends on unrefereed Raghavan. General rule (derived): with an r_3 upper exponent theta, separation holds for k >= 2^{floor(1/theta)}+1. Robust fallbacks: theta=1/9 (Bloom-Sisask) -> k>=513; theta=1/12 (Kelley-Meka) -> k>=4097. If Behrend's exponent 1/2 were also the upper truth, k>=5 would suffice.","seat R52 (seats/grok-report.md); Rankin/O'Bryant BOUND_ZOO; arXiv 2603.27045; arXiv 2302.05537 (overlaps FO09)",'state dependency in FINDINGS/FO09','open','derived')
add('GR53','gap','Weird',"Continuous analogue is degenerate in measure (positive Lebesgue measure forces 3-APs, Lebesgue density) but NOT in dimension: Keleti constructed compact sets of Hausdorff dimension 1 in R with no 3-term AP. So 'density' and 'dimension' versions of #142 diverge completely; Laba-Pramanik show Fourier-dimension hypotheses force APs. Present only in research notes (rn/12, Neon master dossier), not in PORTALS/FINDINGS.",'seat R53 (seats/grok-report.md); keletita.web.elte.hu/papers/triples.pdf; arXiv 0712.3882; rn/12 (overlaps rn/12)','promote to PORTALS with type=theorem','open','reported')
add('GR54','issue','Weird',"Metaphor upgrade: 'the three flows (N, D, k) commute' is stated as a definition/fact in ATLAS and AGENTS. Only the N/D link is a theorem (sandwich, R26); the N/k link is a set of inequalities with no commuting-square content; 'commute' has no defined meaning.",'seat R54 (seats/grok-report.md); ATLAS.md flows section; AGENTS.md (overlaps D-rows)','framing corrected; see ADL1 and the two iterated density limits','fixed','derived')
add('GR55','error','Illogical',"ATLAS falsifier 'A construction with constant < 2.220 -> Behrend is not optimal' is mis-stated twice: (i) Behrend's own constant 2.3548 is already beaten (EHPS), so 'Behrend' must mean 'EHPS'; (ii) a constant change cannot move the exponent 1/2, so it is not a falsifier for exponent-level programs (O-C1 / T1), only for constant-level ones. Update against main: the signpost 'a construction with constant < 2.220' (ATLAS line 399; P12 target c<2.220) has already been met by B050 (2.219010), yet ATLAS still lists it as a future signpost, and ATLAS line 188 still gives c_3 <= 2.220.",'seat R55 (seats/grok-report.md); ATLAS.md lines 375, 380, 431, 438 (overlaps R47)','rewrite falsifiers by strength level','open','derived')
add('GR56','error','Meta',"FINDINGS C04 ('Certificates not archived', hole, evidence 'Ergezer') is half-true: Ergezer (arXiv 2606.04016, 2026-08-24) DOES release verified DRAT/LRAT proofs - for 18 CDCL-closed chunks of the r_3(212) search - so certificates exist externally; what is missing is in-repo certificates for the tabulated r_k(N) (now partly supplied by R39).",'seat R56 (seats/grok-report.md); arXiv 2606.04016 abstract (fetched 2026-11-29 PT); FINDINGS C04 (overlaps C04, B017)','restrict C04 to in-repo; cite 2606.04016','open','verified')
add('GR57','issue','Meta','Timezone drift: Zenodo/arXiv/GitHub timestamps are UTC; the Kiral record (05:31 UTC 29 Nov) is 28 Nov in PT. Several rows mix dates without zone.','seat R57 (seats/grok-report.md); fetch/kiral metadata (overlaps S28)','store UTC + local','open','verified')
add('GR58','concern','Psycho',"Groupthink risk: all seats inherit the same SOURCES list and atlas framing (fixed 20 zones, three flows). No seat is assigned to argue that the problem has NO answer in any reasonable formula class (e.g. r_3/N oscillating at scale exp(sqrt log N)). The 'no-limit theorem' signpost exists but no seat owns it.",'seat R58 (seats/grok-report.md); seat charters; ATLAS signposts','assign a rotating hostile seat (MERGE_PROTOCOL 6 suggests it but nobody holds it)','open','speculation')
add('GR59','dilemma','Irrational','Label-discipline dilemma: AI-generated claims (OpenAI, Kiral, Pollard-Codex) may be correct and load-bearing (the OpenAI Lean bound is kernel-checked), yet the tier rule downgrades all AI sources. Kernel-checked AI artifacts should be labelled by the check (verified for the Lean statement, after statement-fidelity review), not by authorship; prose by authorship.','seat R59 (seats/grok-report.md); R34, R35, R46','split label by artifact type','open','derived')
add('GR60','blindspot','Unknown',"Complexity lens: the tally language {(1^N,1^m): r_3(N) >= m} is in NP and sparse, so by Mahaney's theorem it is not NP-complete unless P=NP (rn/05:174). Hence 'r_3 is hard to compute' cannot be shown by NP-completeness, and the binary-input complexity of N -> r_3(N) is unknown. Not in FINDINGS.",'seat R60 (seats/grok-report.md); rn/05:174 (overlaps rn/05)','promote to FINDINGS as gap','open','derived')
add('GR61','gap','Opposite',"Saturation dual (maximal-but-not-maximum AP-free sets) and the 'minimum size of a maximal 3-AP-free set' are tracked in rn but no computed values in repo; the G4 locking data (R40) is the first exact supersaturation data in repo.",'seat R61 (seats/grok-report.md); lab/g4 results; rn search (overlaps R40)','add saturation table','open','derived')
add('GR62','dilemma','Meta','Merge dilemma: this seat cannot edit shared tables (by brief), yet many rows are mechanical corrections (R28, R29, R04). Leaving them as proposals preserves provenance but keeps known-wrong data live in the canonical tables until the owner merges.','seat R62 (seats/grok-report.md); brief; FINDINGS_PROPOSED.tsv; superseded by this merge','owner merges mechanical rows first','fixed','verified')
add('GR63','concern','Creepy',"Fabrication-shaped artifacts: several repo rows cite 'verified' for statements whose only source is an AI model's summary of a paper (e.g. Raghavan B03). This is exactly the hallucination failure mode the playbook warns about; I found no outright fabricated citation, but status inflation is present.",'seat R63 (seats/grok-report.md); R13; FINDINGS B03 (overlaps B03)','enforce lower-label-wins','open','derived')
add('GR64','issue','Everything',"SELF-REFUTED (kept per AGENTS rule): seat claim 'the atlas never lists Behrend's original constant' is false - BOUND_ZOO B010 lists Behrend 1946 as 2^(-(2.828+o(1)) sqrt(log_2 N)), i.e. 2 sqrt(2) in base 2 = 2 sqrt(2 ln 2) = 2.354820 in natural logs. The exact natural EHPS value 2 sqrt(ln(24/7)) = 2.220039 is now also in B008.",'seat R64 (seats/grok-report.md); lab/g6_formula_screen.py (overlaps B008, B009)','add Behrend constant row','refuted','derived')
add('GR65','gap','Anything',"Higher-k lower-bound shape: Rankin/O'Bryant give r_k >= N exp(-c_k (log N)^{1/s}), s=ceil(log2 k); for k=4 this is exponent 1/2 (same as k=3), so the separation r_3 vs r_4 is NOT implied by any known bounds; it is purely a constant/lower-order question. The atlas presents k=4 alongside k>=5 without this caveat.",'seat R65 (seats/grok-report.md); BOUND_ZOO Rankin rows (overlaps FO09)','add caveat','open','derived')
add('GR66','problem','Meta','No PDF tool in the toolchain specified by the brief (pandoc, weasyprint absent); the white paper PDF was produced via headless Chrome from HTML instead. Layout may differ from a pandoc build.','seat R66 (seats/grok-report.md); grok-dossier/WHITE_PAPER.pdf (overlaps R49)','accept or rebuild with pandoc','fixed','verified')
add('GR67','hole','Unknown','Exact r_3(N) is known only to N=211 (OEIS/Cariboni); r_3(212) in {43,44} is a unit-gap open case (Ergezer 2606.04016, BOUND_ZOO B017, MYTHS M17); any claimed trend in G_3(N) at N<=211 says nothing about asymptotics (log log 211 = 1.68). The atlas fits to beta/periods (lab/tests beta3 fits) must be labelled numerical-only, never evidence for 1/6 vs 1/2.',"seat R67 (seats/grok-report.md); repo lab/tests beta3_fits; AGENTS 'never fit asymptotics to small N' (overlaps D-rows)",'label fits speculation','open','derived')
add('GR68','conflict','Meta','Range conflict: neon4 C13 reports Maker-Breaker k=3 thresholds (5, 10) for one move-order convention; the atlas cites one number. This seat confirms both and adds k=4 (13, 17).','seat R68 (seats/grok-report.md); neon4-dossier/CLAIMS.md C13; lab/g3_maker_breaker.json (overlaps neon C13, R41)','keep both conventions','open','computer-assisted')
add('GR69','gap','Meta','Provenance gap: BOUND_ZOO B017 cites arXiv 2606.04016 (Ergezer) but SOURCES.md has no entry for it; it is the only arXiv id in BOUND_ZOO/FINDINGS/PORTALS absent from SOURCES (scripted scan).','seat R69 (seats/grok-report.md); grep scan of arXiv ids in BOUND_ZOO.csv, FINDINGS.tsv, PORTALS.csv vs SOURCES.md (overlaps B017)','add SOURCES row (tier P, 2026-08-24)','open','verified')
add("GR70","concern","Uncanny Valley","Typed G2 progression and cardinality clauses now have a general projection theorem. Assigning cell identifiers and encoding and parsing DIMACS are checked on the archived cases and still lack a general semantic proof.","lean/G2SequentialCounter.lean; lean/ExportG2Counter.lean; lab/astra_audit/check_lean_clauses.py; seats/grok-report.md (historical R70)","prove correctness of first-use numbering and of DIMACS serialization and parsing","open","derived")
add('GR71','issue','Anything',"Neon C13 and this seat's G3 both compute the Maker-Breaker game with Maker needing a k-AP; neither handles the Avoider-Enforcer or Waiter-Client versions, which are the 'opposite' games relevant to forcing APs. Uncomputed.",'seat R71 (seats/grok-report.md); lab/g3_maker_breaker.py (overlaps neon C13, R41)','compute Avoider-Enforcer thresholds','open','derived')
# Grok audit (round 4, 2026-11-30, against e403bc5): full-tree audit; see seats/grok-audit.md. Append-only.
add('GR72','gap','Meta',"At e403bc5 the largest body of work was uncommitted on the owner's Z: drive: the Opus research dossier (132 untracked files, about 11 MB, roughly 4,100 register rows), reports/, lean_drafts, plateau_d19, mcode probe and notes files, and the Google AI paste. This was a single-disk loss risk, and canonical FINDINGS was stale against it. Commits cffba7a..de70a2e (2026-11-30 06:21-06:38 PT) committed most of it (overlaps AU02). At de70a2e, in-progress untracked work remains: the Neon wave3 lab, Lean files Base5Saturation4 and PatchedGrammarRefutation, repo.yaml, docs/BUILD_STANDARD_COMPLIANCE.md, and scripts/audit_* files.",'git status at e403bc5 and at de70a2e; seats/grok-audit.md s2','owner: commit or discard the remaining in-progress files deliberately','fixed','verified')
add('GR73','error','Distorted',"BOUND_ZOO B046 (label computer-assisted), README.md:101 and FINDINGS D12 still state |states(beta_3(D))| = I_3(2D) 'for D=1..16'. ATLAS.md:138 already states it as a Theorem with proof; lab/out/dedupe.json verifies D=1..19 (V(19)=14,273,328). Edge count also has a closed form E(D) = I_3(2D+1): a 3-AP inside a window of length 2D+1 has step <= D, so edges = 3-AP-free windows of length 2D+1; matches OEIS A051013 for D=1..19 incl. B052's 19,925,242 edges. Same result as Opus Theorem D (E142-C-0447, E142-C-1688).",'BOUND_ZOO.csv:49; README.md:101; FINDINGS D12; ATLAS.md:138-142; lab/out/dedupe.json state_identity_V_eq_I3_2D_D1_19','relabel B046 derived (proof) and add the edge identity','open','derived')
add('GR74','bug','Nothing',"lab/dedupe.py can never merge two FINDINGS rows. The fingerprint key includes witness_dep (dedupe.py:158-178 at de70a2e; the key also now includes status and proof_status), and ingestion sets witness_dep to f'FINDINGS:{cid}' (dedupe.py:620) or f'OPUS:{cid}' (:642), which is unique per row. Result: duplicates_merged=0 and subsumption_edges=0 by construction over 323 claims at de70a2e, while near-verbatim pairs B30/M29 ('Four targets ... exponent, constant, multiplicative, relative', Jaccard 0.86) and B03/B26 (1/9 superseded by Raghavan 1/6) stay separate. The idempotence test passes vacuously.",'lab/dedupe.py:158-178,620,642; lab/out/dedupe.json counts; FINDINGS B30,M29,B03,B26,B05,B11','owner: derive witness_dep from evidence, not the row id; re-run tests (not edited here: changes outputs)','open','verified')
add('GR75', 'bug', 'Illogical', 'The original graph omitted seats/CONFLICTS.tsv at de70a2e. The current intake preserves every authored conflict row, its columns and status counts separately from ID-to-ID graph edges.', 'lab/dedupe.py read_conflict_register; seats/CONFLICTS.tsv; lab/out/dedupe.json', 'retain the complete authored register alongside inferred edges', 'fixed', 'verified')
add('GR76','issue','Meta','dedupe.py seat inference: the GR->GLM misattribution reported in round 2 is fixed in 5b89380 (dedupe.py:613 at de70a2e maps GR to Grok), but every prefix other than AS/GR still defaults to GLM, so 166 claims incl. S/D/X/B rows written by other seats are attributed to GLM.','lab/dedupe.py:613; git show 5b89380','map prefixes to seats from seats/PROVENANCE.md','open','verified')
add('GR77','problem','Creepy','lab/out/beta3_D19.json and lab/out/beta3_D20.json are tracked 0-byte files; the matching .err files hold Python MemoryError traces. An empty JSON in the evidence folder looks like a result. The true values (8/27) exist only via B052 (Neon Rust + C++ replay). Opus E142-G-0628 notes the MemoryError only.','lab/out/beta3_D19.json (0 B); lab/out/beta3_D20.json (0 B); lab/out/beta3_D19.err; beta3_D20.err',"replace with a stub saying 'run failed, see B052' or remove from the index (owner)",'open','verified')
add('GR78','conflict','Meta',".gitignore:22 '*.log' contradicts .gitignore:38 'Keep lab/out: it is evidence': 85 of 86 .log files on disk are ignored, incl. 49 in erdos142-opus-computation/cross_model_audit/logs and lab/out/analysis_run.log, entropy_run.log, beta_extension.log, lean_axioms.log. 55 tracked files also match ignore rules (neon4 .lake build tree, rust).",'.gitignore:22,38; git ls-files -i -c --exclude-standard (55); git status --ignored','un-ignore lab/out/*.log and cross_model_audit/logs or move logs to .txt','open','verified')
add('GR79','conflict','Meta',"justfile:35-37 'clean' runs rm -rf lab/out and deletes BOUND_ZOO.csv, ZONES.csv, PORTALS.csv, FINDINGS.tsv. This contradicts AGENTS never-delete and the evidence rule; rm also fails in PowerShell, the owner's shell.",'justfile:35-37; AGENTS.md rules','make clean remove only caches; or drop it','open','verified')
add('GR80','issue','Uncanny Valley',"26 build binaries are tracked (6 .exe, 3 .pdb >1 MB, 9 .olean, plus .ilean/.hash/.trace/.c in lean/.lake and neon4-dossier/lean/.lake despite neon4's own .gitignore). With tracked .lake, 'lake build' is a 0.16 s no-op replay, so a stale or tampered olean would pass. Rebuilt from empty .lake on the box (Lean v4.35.0): lean/ and neon4-dossier/lean build; leanchecker --fresh exits 0 for both (58 s, 61 s); axioms as logged.","git ls-files '*.exe' '*.pdb' '*.olean'; neon4-dossier/lean/.gitignore; box replay 2026-11-30",'untrack .lake, .exe, .pdb; keep hashes in a manifest instead','open','verified')
add('GR81','gap','Meta','Build-standard compliance (I:/All GH Repos/Repo Checklist/build-standard/audit-checks.tsv, mechanical rules): core 14 pass / 12 FAIL / 8 manual / 4 n/a; recommended 10/18/4/5; advanced 2/5/3/5. At de70a2e there is no tracked repo.yaml and no audit entry in HARDENING_LOG; a concurrent lane has untracked repo.yaml, docs/BUILD_STANDARD_COMPLIANCE.md and scripts/audit_build_standard.py in progress. Core FAILs: A04 usage heading, A08 tags, A24 binaries, A33 config doc, A40 docs/ai.md budget, B01 justfile reproduce, B04 CLAIMS.md, B16 sanitizers, B34 evals/, B37 SHA256SUMS in CI, B42 falsifiers in CLAIMS.md, B43 REPLICATION.md. B37 and B42 have substance elsewhere (MANIFEST.sha256; ATLAS falsifiers) but not where the standard looks.','seats/grok-audit.md s7; audit-checks.tsv','owner chooses which checks to adopt','open','verified')
add('GR82','issue','Weird',"Version drift: VERSION, README and the RELEASE_MANIFEST header (hard-coded in scripts/make_manifest.py:37) say v0.1.0 2026-11-29, but content changed through 2026-11-30 06:38 PT (de70a2e) and the repo has no git tags. 'sha256sum -c RELEASE_MANIFEST.sha256' fails on the Windows worktree (288 CRLF files under core.autocrlf=true; 30 mixed-EOL); it passes on a fresh LF clone (all 572 entries match HEAD blobs).",'VERSION; scripts/make_manifest.py:37; RELEASE_MANIFEST.sha256:1; git tag (empty)','bump version or tag; document LF-clone verification','open','verified')
add('GR83', 'error', 'Meta', 'The Opus source report used evidence labels as classes in FO05, FO06, FO07, FO09, FO21, FO25, FO26 and FO28. The normalized claim graph supplies a finding class on intake and retains the authored entries and proof labels.', 'seats/opus-report.md; lab/dedupe.py; lab/out/dedupe.json', 'preserve source-class provenance and the separate proof label', 'fixed', 'verified')
add('GR84','error','Distorted',"ATLAS.md:263 (de70a2e) dates Elkin's construction 2008; the paper is Israel J. Math. 184 (2011) (DOI 10.1007/s11856-011-0061-1; SODA 2010 version). ATLAS.md:262-263 print Behrend's natural-log constant 2*sqrt(2 ln 2) = 2.354820 as 2.354 (truncated; rounds to 2.355).",'ATLAS.md:262-263; Crossref 10.1007/s11856-011-0061-1','Elkin 2011; 2.3548','open','verified')
add('GR85','gap','Meta','CI (.github/workflows/ci.yml) runs gen_tables, analysis, dedupe, unittest, verify_halves and a few lab checks, but not astra_saturation4.py, neon_plateau_replay, sparse_formal/replay_constant.py, or any Lean build, #print axioms, or leanchecker. Formal claims are never re-checked in CI.','.github/workflows/ci.yml:20-49','add report-only Lean and replay jobs','open','verified')
add('GR86','error','Bizarre',"'hexagon:2610.00151v1' (Opus 06_analogues_comparative_landscape.md:261; 93_claims_ledger.csv:310, row E142-C-0309) collides with an unrelated arXiv id: 2610.00151 is 'Intrusion Detection for Agentic Processes'. Same pattern as X34. All 279 arXiv ids elsewhere resolve.",'research_notes/.../06_analogues_comparative_landscape.md:261; 93_claims_ledger.csv:310; arXiv API 2026-11-30','rename the local tag so it cannot parse as an arXiv id','open','verified')
add('GR87','issue','Unusual','mcode-lab/notes/pollard_codex_excerpt.txt contains NUL and other control characters (lines 10, 137, 138, 152, 173, 175, 181, 182, 185), so git treats it as binary: it is not diffable or greppable on GitHub.','mcode-lab/notes/pollard_codex_excerpt.txt:10,137,138,152,173,175,181,182,185','strip control chars (owner/mcode lane)','open','verified')
add('GR88','error','Nonsense',"'Google AI Search Ideas.txt' (a 3,644-line paste of AI answers, committed unlabelled in cffba7a) contains factual errors: L3625 'Kushal Raghavan' (the author is Rushil Raghavan); L223 and L1083 put the base-2 constant 2.667 inside N exp(-c sqrt(log N)) (natural-log value is 2.220); L294 says the finite-field model is 'where #142 was solved' (#142 is open; teorth problems.yaml); L389 'Lower bound alpha_4 = 1/3' contradicts Rankin's 1/ceil(log2 k) = 1/2 for k=4, given in its own next column.",'Google AI Search Ideas.txt:223,294,389,1083,3625','label the file as unverified AI output; do not cite it','open','verified')
add('GR89','issue','Unknown','Link and citation check: 1261 URLs (1077 unique non-capture), about 1008 return HTTP 200. Dead: old.renyi.hu/~szemered/pub.html and the www2.math.ethz.ch EJC mirror v13i1r99.pdf (both in Opus dossier files, committed in cffba7a). The rest are 403 bot blocks or plain http:// (HTTP 500 from box egress) and stay unverified. 279/279 arXiv ids resolve; all 149 DOI strings resolve or are regex artifacts (Crossref 404s for real DOIs such as 10.19086/da.91076 were confirmed on the publisher site).','research_notes/.../12_conceptual_blockbusting_divergent.md:170; .../07_connections_portal_tunnels.md:340; seats/grok-audit.md s5','replace dead mirrors (EJC canonical URL)','open','verified')
add('GR90','problem','Opposite',"mcode's open 'Roth-escape tail p > 60' closes effectively. With mcode's own convention (step p/2 forbidden for even p), a 3-AP-free A in Z_p lifts to a p-periodic integer set avoiding every step not divisible by p, in particular steps 1..p-1, so cap_3(Z_p)/p <= beta_3(p-1) <= beta_3(19) = 8/27 < 6/19 for every p >= 20 (beta_3 non-increasing; B052). The D=12 Roth-escape verdict therefore holds over all periods p >= 13, and 'Roth is ineffective' is not the obstacle. FINDINGS MC03 records the dichotomy for 1<=D<=16 but not the tail. Overlaps Opus E142-X-339.",'mcode-lab/WHITE_PAPER_Erdos142.md:264; FINDINGS MC03; mcode-lab/notes/REVIEW_REQUEST_ISSUE.md:43; BOUND_ZOO B052','mcode lane: cite the bound and drop the tail caveat','open','derived')
add('GR91','blindspot','Strange',"arXiv 2611.20408 (Cheong, Pham, Quang-Ham; equilateral-triangle-free sets in F_p^2), Prop 1.2: F(p) >= 6^{-2 log_3|C|} p^{2 log_3|C|/n} for any cap set C in F_3^n. The FunSearch capacity 2.2202 gives exponents 1.452008666 and 1.726004333 (reproduced). Since cap sets are supermultiplicative, Lu's capacity 2.2292 (unrefereed) would give 1.4593734 - eps and 1.7296867 - eps. This is a finite-field Roth cousin, not #142 itself. It is absent from the atlas and the Opus registers.",'arXiv:2611.20408 Prop 1.2; local recomputation','add to the adjacent-problem portal; conditional on Lu','open','derived')
add('GR92','issue','Unknown',"Strjker (Zenodo 10.5281/zenodo.24664164, 29 Nov 2026): mu = 44111015246018168349116613089/518400000000000000000000000000 ~ 0.08509069 exceeds EHPS 49/576 by 2.12e-5 (below the one-cell resolution 1/41472 = 2.41e-5), giving C = sqrt(2 ln(1/mu)) = 2.2199269 (base 2: 2.666404). It is weaker than 555tery ((73/250)^2 = 0.085264 > mu). It appears in 73 Opus dossier rows but not in canonical BOUND_ZOO/FINDINGS. Candidate history row for teorth PR #483 (owner's call).",'Zenodo 24664164; exact rational arithmetic','owner: add a history row to BOUND_ZOO and PR #483 or not','open','reported')
add('GR93','error','Distorted',"lean/Erdos142Patched.lean:15 says 'The single sorry', but the file has two (lines 128 and 133: erdos_142_patched and erdos_142_patched_three). Line 101 says floor truncation 'is harmless for asymptotics'. That is false: pow(const 2, log var) evaluates to 2^floor(log2 N), which ranges over [N/2, N] and is not RelOne-related to N. An untracked, in-progress Neon file (neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean, seen at 06:4x PT) formalizes the same 2^log2 counterexample. Opus E142-G-0056 / E142-X-216 also record (reported, not checked here) that the grammar {+, monus, floor-div, x^y} expresses every Kalmar-elementary function (Mazzanti 2002). That would make r_k itself expressible and reopen the vacuity.",'lean/Erdos142Patched.lean:15,101,128,133; E142-G-0056','fix the comments; decide the grammar question before upstreaming','open','derived')
add('GR94','gap','Meta','White-paper playbook s8 (43 items): met or verified on the box are #2 (forbidden-token grep: only the documented sorries in lean/; the neon hit is a comment), #3 axioms, #6 clean build from empty .lake, and s1 step 4 leanchecker --fresh. Not met: #4 axioms pasted in README and regenerated in CI, #5 lint, #7 lake check --paranoid (could not run on the box: bwrap cannot create /run/user), #9 comparator, #11 blueprint, #13 cake_lpr, #26 timestamps, #27 tag, #28 attestation, #29 DOI/SWHID, #41 outside reproduction, #42 10-pass log. The s9 six-class taxonomy conflict is GR36.','I:/White Papers/DEFENSIBLE_INDEPENDENT_AI_RESEARCH_PLAYBOOK.md s1,s8,s9; box logs','owner: pick release-gate items','open','verified')
add('GR95','gap','Meta',"Not executed or verified in this audit (kept as gaps): Mathlib/FormalConjectures Lean (opus-dossier/lab/sparse_formal, erdos142-opus-computation/lean_drafts); sparse_formal/replay_constant.py (needs a checkout argument); lake check --paranoid; 403 and http:// links; the EHPS 'Duke Math. J., to appear' status. The Opus registers (~4,100 rows) were machine-scanned and keyword-deduplicated, not hand-read. GR49 (no Lean toolchain) is resolved for the two core-only projects. The delta e403bc5..de70a2e (288 files, +88,300/-3,942 lines: AUDIT_*, white-paper/ pack, MCode seat merge, dedupe.py rewrite) landed during this audit. It was checked only against these rows and was not audited line by line.",'seats/grok-audit.md s10','future seat','open','verified')
add('GR96', 'issue', 'Meta', 'The README repository map omitted Grok and MCode from the contributor list. Its seats entry now names all six contributor groups, including Fable/Opus.', 'README.md repository map; seats/grok.md; seats/mcode.md; seats/opus-report.md', 'keep the repository map aligned with contributor reports', 'fixed', 'verified')

add("AS20","problem","Opposite","Minimum saturated four-term-free size is 7 throughout [12,16] and 8 throughout [17,20], with three minimizers at 20.","seats/astra-saturation4.md","larger intervals and growth rate open","accepted","computer-assisted")

add("ASPB1","problem","Distorted","For steps 1..19 forbidden, T27 >= 55|A|-16N-224 for an N-site word. Forbidding step 27 gives limiting density <=16/55.","lab/astra_phase_breaks/README.md; seats/astra-sparse-differences.md A8","exact cutoff-27 optimum open","accepted","computer-assisted")
add("ASPB2","blindspot","Strange","Density-maximizing infinite words can switch between maximizing orbits with zero-density phase breaks.","seats/astra-periodic-stability.md","retain invariant measures and interval quantifiers","accepted","derived")

add("ASPB3","gap","Weird","Two unconditioned run counts gave beta_3([27]) <= 25/86 and interval width 3/602. AML2 improves the upper bound using adjacent-site information.","lab/astra_phase_breaks/README.md; seats/astra-sparse-differences.md A9","exact value open","open","computer-assisted")

add('MC01', 'error', 'Illogical', 'The cyclic Roth function cap_3(Z_p) is OVER-counted for even p unless the degenerate difference d = p/2 is included: for even p the family d = p/2 is the genuine integer progression x, x+p/2, x+p with residues r, r+p/2, r, so the constraint x_r + x_{r+p/2} + x_r <= 2 forbids x_r = x_{r+p/2} = 1. Forbidding only d <= floor((p-1)/2) reported cap_3(Z_14) = 6 (truth 4) and cap_3(Z_18) = 8 (truth 5), and would have manufactured a spurious Roth escape at every cutoff. Caught by cross-checking the caps against the certified beta_3(D) values, since a cap larger than a certified optimum is impossible. The earlier bounded-difference computations are NOT affected: they forbid actual integer differences 1..D, which include p/2 whenever p/2 <= D.', 'seat MC01 (seats/mcode-report.md); mcode-lab/probe/mcode_roth_escape.py cap3_of_zp; mcode-lab/results/roth_caps_cache.json', "keep the fix; add a cap-vs-certified-optimum assertion to the probe's self-test", 'fixed', 'computer-assisted')
add("MC02", "gap", "Distorted",
    "MCode attempted all 58 periods from 3 through 60, and separately period 177. HiGHS returned 52 numeric cyclic capacities in the archived outputs. The other seven entries are null. Counting the separate attempt at 177 gives 59 attempts in total.",
    "seats/mcode-report.md (original handoff); mcode-lab/results/roth_caps_cache.json; lab/atlas_review_20261130/verify_cyclic_coverage.py; ACAP1",
    "The MCode capacity at period 177 remains unresolved by this run.", "open", "computer-assisted")
add('MC03', 'gap', 'Distorted', 'ROTH ESCAPE: for every cutoff 1 <= D <= 16 except D = 12 the certified extremizer of beta_3(D) is a genuine 3-term-progression-free set (its first progression difference equals its period) and its density is exactly cap_3(Z_p)/p at the optimal period. At D = 12 it is NOT: the extremizer has 56 residues in Z_177 and CONTAINS a 3-term progression of common difference 13, while the best fully progression-free density at any period p >= 13 is cap_3(Z_19)/19 = 6/19. Margin 56/177 - 6/19 = 2/3363, the same quantity as the known micro-drop. So the local density function is a SHADOW of r_k(N), not a rescaled copy: as D grows the local optimum exploits the small-difference restriction instead of Roth-type avoidance.', 'seat MC03 (seats/mcode-report.md); mcode-lab/results/roth_escape.json; BOUND_ZOO MCB05, MCB06; ATLAS.md sec 3.3 (the step-13 fact was already visible there, but never quantified against the Roth function)', 'state the dichotomy in ATLAS.md 3.3; it is the sharpest available evidence that the D-flow and the N-flow are different objects', 'open', 'computer-assisted')
add('MC04', 'issue', 'Distorted', 'Three of the nineteen recorded higher-density witnesses in erdos142-codex-computation/constraint_cores.json are VALID but NOT TIGHT: family (2,3,4,7,8) has a witness of density 5/11 while the true density is 6/11; family (2,3,6,7,8) has a witness of density 1/2 (period 14) while the true density is 10/19 (period 19); family (3,4,5,6,7,8) has a witness of density 5/11 while the true density is 6/11. The stored verifier only checks that a witness is admissible and exceeds 4/9, so it cannot detect this. Better witnesses are supplied.', 'seat MC04 (seats/mcode-report.md); mcode-lab/results/frontier_classification.json; erdos142-codex-computation/constraint_cores.json', 'add a tightness check to the constraint_cores verifier and refresh the three witnesses', 'open', 'computer-assisted')
add('MC05', 'blindspot', 'Unknown', "A bounded-period witness search is a LOWER-BOUND DEVICE: a periodic witness of density c/p proves only beta_k(D) >= c/p, so widening the search can never raise a recorded optimum whose exact value is already certified. The earlier short-witness search (periods 1..14) therefore cannot decide the question it was used to decide, and the same holds for the atlas's own period-bounded D=19 attempt, whose output lab/out/beta3_D19.json is empty while BOUND_ZOO B052 asserts the exact value 8/27 for D=19..26 from a different engine (Neon4 Rust solver). Two routes, one of which fails in-repo.", 'seat MC05 (seats/mcode-report.md); mcode-lab/results/roth_escape.json; lab/out/beta3_D19.json (empty) and lab/out/beta3_D19.err; BOUND_ZOO B044, B052', "say 'lower-bound device' wherever a bounded search is cited as a decision procedure", 'open', 'derived')
add("MC06", "gap", "Distorted",
    "MCode certified beta_4(7) = beta_4(8) = 6/11 and beta_5(6) = 11/17. Raff and Zeilberger's printed table includes both four-term entries and ends at D=5 in its five-term column. The MCode five-term entry extends that particular column by one cutoff. Worldwide priority remains unverified.",
    "seats/mcode-report.md (original handoff); MCB01, MCB02, MCB03; Raff and Zeilberger (2009), p. 2, https://arxiv.org/pdf/0907.2831",
    "Attribute the four-term values to the 2009 table and the independent certificates to MCode.", "fixed", "computer-assisted")
add('MC07', 'blindspot', 'Distorted', 'The optimal period can JUMP by an order of magnitude: the certified extremizer periods are 3,3,4,9,9,9,9,9,10,11,12,177,19,19,19,19 for D=1..16. Any procedure that assumes the period grows smoothly with D will fail at D=12, where the optimum period is 177 and the next one is 19.', 'seat MC07 (seats/mcode-report.md); BOUND_ZOO MCB07; ATLAS.md sec 3.3', 'add the period-jump to the ATLAS period table; it bears on Program D (slow variation of beta_k)', 'open', 'computer-assisted')
add('MC08', 'conflict', 'Meta', "ATLAS.md sec 3.3 says 'The exact value at D=19 is open' while BOUND_ZOO B052 asserts beta_3(D) = 8/27 exactly for 19 <= D <= 26 (Neon4 Rust solver + independent Rust verifier + C++ replay). Not a contradiction in the mathematics: the canonical lab's OWN D=19 attempt failed (lab/out/beta3_D19.json is 0 bytes with lab/out/beta3_D19.err) and the value comes from a different engine. The wording should say 'not computed by the canonical lab' rather than 'open'.", 'seat MC08 (seats/mcode-report.md); ATLAS.md sec 3.3; BOUND_ZOO B044, B052; lab/out/beta3_D19.json, lab/out/beta3_D19.err; seats/CONFLICTS.tsv MCC01', "reword ATLAS sec 3.3 to separate 'not computed in-repo' from 'open'", 'open', 'derived')
add('MC09', 'conflict', 'Illogical', "TERMINOLOGY COLLISION: O'Bryant's r_{k,D}(N) (arXiv:0811.3057) counts subsets with no k-term D-PROGRESSION, i.e. no k values lying on a polynomial of degree at most D. The atlas's bounded-difference quantity forbids k-term ARITHMETIC progressions whose common difference is at most D. The two objects are described in the same words and coincide only at D = 1 (a degree-at-most-1 polynomial progression is an arithmetic progression). Any statement of the form 'r_{k,D}' in this dossier must say which one is meant.", "seat MC09 (seats/mcode-report.md); arXiv:0811.3057 (O'Bryant); ATLAS.md sec 3.1; SCALE_COMPARISON.md", 'add a crosswalk row; reserve alpha_{k,D} for the difference-bounded quantity', 'open', 'verified')
add('MC10', 'error', 'Strange', "The concurrent workspace dossier cites arXiv:2402.17995 under the title 'Quasipolynomial bounds on the inverse theorem for the Gowers U^{s+1}[N]-norm'. The arXiv record for that identifier is 'Improved Bounds for Szemeredi's Theorem' (Leng, Sah, Sawhney), and its theorem is stated for k >= 5: r_k(N) << N exp(-(log log N)^{c_k}). The bound itself was quoted correctly; only the title and the k-range were wrong. Every arXiv identifier cited in the COMB-039 white paper was re-fetched and checked against the arXiv record.", 'seat MC10 (seats/mcode-report.md); arXiv:2402.17995; mcode-lab/WHITE_PAPER_Erdos142.md sec 8', 'correct the title and add the k>=5 qualifier wherever that bound is quoted', 'open', 'verified')
add('MC11', 'hole', 'Meta', 'No test in lab/tests checks the bounded-difference table against an independent implementation, and none checks witness tightness. The table beta_3.csv is therefore pinned only to the codex certificates it was derived from. A cross-implementation check (tropical max-plus versus cyclic MILP) plus a tightness assertion would close the gap.', 'seat MC11 (seats/mcode-report.md); lab/tests/test_lab.py; lab/out/beta3.csv', 'add the cross-implementation and tightness checks to lab/tests', 'open', 'verified')
add('MC12', 'concern', 'Creepy', "A 'verified' label on a bounded-difference value means three independent things at once: the density is right, the certificate is sound, and the witness is tight. In this dossier the third is not checked anywhere, and three of nineteen witnesses fail it (MC04). Any downstream argument that uses a witness rather than the value inherits the weakness.", 'seat MC12 (seats/mcode-report.md); MC04; constraint_cores.json', 'split the label: density, certificate, tightness', 'open', 'derived')
add("ADL1", "error", "All", "Taking N then k to infinity in r_k(N)/N gives 0; reversing those limits gives 1.", "seats/astra-diagonal-limits.md; S48; GR54", "ordinary limit-order interpretation refuted", "accepted", "derived")
add("ADL2", "blindspot", "Unknown", "For a prime p<=k, excluding one digit per active valuation gives r_k(N)>=ceil(N(1-1/p)^m), p^m>floor((N-1)/(k-1)) with m minimal nonnegative.", "seats/astra-diagonal-limits.md; lab/astra_audit/check_diagonal.py; S48", "historical priority of finite formulation unknown", "accepted", "derived")
add("ADL3", "problem", "Strange", "One nondecreasing k(N) tending to infinity and o(log N) realizes every density in [0,1] along subsequences.", "seats/astra-diagonal-limits.md; S48", "applies to growing k", "accepted", "derived")
add("AML1", "blindspot", "Opposite", "The exact optimum of all 27 scalar run-count inequalities on the cutoff-19 graph is 25/86.", "lab/astra_multilag/README.md; lab/astra_multilag/replay.py", "keep the relaxation distinct from the true optimum", "accepted", "computer-assisted")
add("AML2", "gap", "Weird", "Conditioned markers give beta_3([19] union {21,27}) <= 384/1321, a bound on that restricted step set. The exact consecutive cutoff-27 density is 2/7 (Astra strict prefix, 2026-12-01), so the full-cutoff gap is closed.", "lab/astra_multilag/README.md; lab/astra_cyclic27/README.md", "keep the restricted-step bound distinct from the full-cutoff value", "fixed", "computer-assisted")
add("AAR1", "error", "Distorted", "Historical claim: the finite interval maximum is always at most N times the limiting cutoff density. At k=3,D=1,N=2 the witness has size 2 and the proposed upper bound is 4/3.", "seats/astra-claim-review.md", "preserve original claim with explicit counterexample", "refuted", "derived")
add("AAR2", "error", "Unreasonable", "The restricted pairwise LP omits Sherali-Adams rows. On seven sites full one-round SA has optimum 4; the restricted LP reports 14/3.", "seats/astra-claim-review.md", "retain exact five-inequality certificate", "accepted", "derived")
add("AAR3", "issue", "Uncanny Valley", "The surviving uniform half-density moment construction is a feasibility lower bound. The old compound N06 additionally claimed an invalid all-N SA equality.", "neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean; seats/astra-claim-review.md", "preserve provenance and keep the two claims separate", "accepted", "verified")
add("AAR4", "bug", "Meta", "The old merge key could equate claims with different quantifiers, conditions, or evidence statuses and erase a refutation.", "lab/dedupe.py; lab/tests/test_audit_dedupe.py", "preserve metadata and mathematical case distinctions", "fixed", "verified")
add("AAR5", "issue", "Creepy", "Two zero-byte legacy JSON outputs are failed memory-limited runs; later exact certificates resolve the density at cutoffs 19 and 20.", "lab/out/beta3_D19.err; lab/out/beta3_D20.err; lab/astra_audit/README.md", "retain logs and distinguish failure from a zero result", "accepted", "verified")

add('MC13','gap','Meta',"requirements.txt in this atlas is EMPTY, yet scripts/build_white_paper.py imports 'markdown' and 'yaml' and lab/analysis.py re-runs the verified certificates. The white-paper pack therefore cannot be rebuilt from a clean environment: this seat hit ModuleNotFoundError and had to fall back on a system interpreter that happened to have markdown 3.11.3. The build standard's B01/B02 (reproducible build, pinned toolchains) is not satisfiable as written. Declaring the two dependencies and pinning them is a two-line fix.",'seat MC13 (seats/mcode-report.md); requirements.txt (0 bytes); scripts/build_white_paper.py imports; build attempt 2026-11-30','write the dependencies into requirements.txt with pins','open','verified')

add("ADL4", "conflict", "All", "All six iterated limits of the three-parameter occupied fraction can be evaluated: zero in the two orders with k outermost, one in the other four.", "seats/astra-diagonal-limits.md", "fixed-k relative rates remain open", "accepted", "derived")
add("AAR6", "bug", "Distorted", "The reduced denominator of a density need not be an attaining period. For D=3,9,11 the witness words have lengths 4,10,12.", "lab/analysis.py; seats/astra-claim-review.md", "read the saved witness length", "fixed", "verified")

add("AAR7", "bug", "Meta", "Pre-audit graph code could infer logical implication between unrelated formulas from accuracy ranks alone and could miss a two-edge support chain.", "seats/astra-claim-review.md; lab/tests/test_dedupe.py", "test target identity and grounded reachability", "fixed", "verified")
add("AAR8", "error", "Distorted", "The original research figures clipped six partition roots, misplaced the N=211 arrow, and labeled separate raw series with a spurious equality.", "lab/astra_audit/figures/README.md", "preserve original data and publish the attributed redraws", "fixed", "verified")

add("ASA1", "problem", "Opposite", "The full first-round Sherali-Adams optimum for the interval triple-AP hypergraph equals 4N/7 for every N>=11. At N=10 it is 166/29, so the threshold is sharp.", "seats/astra-full-sa.md; lab/astra_sa_blocks/check.py; Neon wave-3 full-SA model", "the true integer optimum and higher relaxations remain distinct targets", "accepted", "computer-assisted")
add("ASA2", "blindspot", "Weird", "At N=11,12,13 no fractional exact vertex-cover by nonnegative sums of the five-row seven-site tiles exists. Every tile has nonnegative price but the total vertex price is negative.", "lab/astra_sa_blocks/tile_obstruction.py", "use general SA inequalities for the base-block certificates", "accepted", "computer-assisted")

add("APS1", "problem", "Opposite", "Adding positive semidefiniteness to the full first lift changes the limiting optimum density to 1/2. For every N,L>=1 the window upper bound is (N+L-1)(L+1)/(2L), and Dash gave the half-density witness.", "seats/astra-psd-windows.md; Dash 2001 chapter 6 equation (6.5)", "the finite nonuniform PSD optimum remains unknown in general", "accepted", "derived")

add("APS2", "problem", "Opposite", "The two first lifts coincide exactly for interval lengths 1 through 14. The PSD-strengthened optimum is strictly smaller for every N>=15, with G(15)<=17/2.", "lab/astra_psd_onset/README.md", "exact finite PSD optima above the threshold remain open in general", "accepted", "computer-assisted")
add("AAR9", "bug", "Meta", "The graph export now retains the complete authored conflicts register separately from explicit claim-to-claim edges. Specific shared sources can support an exact duplicate merge across row IDs.", "lab/dedupe.py; lab/tests/test_audit_dedupe.py", "retain independent witnesses and original resolutions", "fixed", "verified")
add("AAR10", "concern", "Uncanny Valley", "The combined Lean theorem characterizes AP-free subsets meeting a threshold for every finite interval, every progression length of at least two, and every threshold from one through the interval length. The exported progression and counter rows match all 312 archived CNF hashes.", "lean/G2SequentialCounter.lean; lean/ProgressionClauses.lean; lab/astra_audit/check_lean_clauses.py; lab/astra_audit/encoding-proof.md", "prove that first-use auxiliary numbering and DIMACS serialization preserve the typed clause interpretation", "accepted", "computer-assisted")
add("AAR11", "gap", "Uncanny Valley", "All 312 nontrivial upper proofs in the four Grok finite registers were independently regenerated, matched to their original hashes, and accepted by drat-trim. The 326 lower witnesses were separately verified.", "lab/astra_audit/trace-replay.tsv; lab/astra_audit/verify_grok_proof.py; seats/astra-closure.md", "retain each result's finite validity range", "fixed", "computer-assisted")

# --- MCode's later Google-AI reconstruction (MCGA) and MCode seat rows (MC14+) ---
add("MCGA01", "error", "Illogical", "The dump's small-N table gives r_3(100) = 30. The exact value is 27 (OEIS A003002; archive opus-dossier/data/b003002.txt). The dump's own later blocks compute r_3(26..42) correctly, so it contradicts itself inside one file.", "google-ai-search/FIDELITY.md row 12; google-ai-search/INDEX.md block 21 (lines 1274-1288); OEIS A003002", "keep 27; treat the dump's table as unverified", "open", "verified")
add("MCGA02", "error", "Illogical", "The dump states that nobody on Earth knows r_3(150). It is 35; OEIS A003002 tabulates exact values to 211 and the Opus solver certifies to N = 152.", "google-ai-search/FIDELITY.md row 13; google-ai-search/INDEX.md block 22 (lines 1291-1301); OEIS A003002", "keep 35", "open", "verified")
add("MCGA03", "error", "Distorted", "The dump gives the k = 4 lower bound as N exp(-c (log N)^(1/3)). The Rankin/O'Bryant staircase is 1/ceil(log2 k), so k = 4 gives 1/2; the exponent 1/3 belongs to the k = 5..8 step.", "google-ai-search/FIDELITY.md row 5; google-ai-search/INDEX.md block 02; BOUND_ZOO Rankin and O'Bryant rows", "correct the exponent wherever the dump is quoted", "open", "verified")
add("MCGA04", "error", "Distorted", "The dump presents the Kelley-Meka exponent 1/12 as the current k = 3 upper bound. It was superseded twice: 1/9 (Bloom-Sisask 2023) and then (log N / log log N)^(1/6) (Raghavan 2026).", "google-ai-search/FIDELITY.md rows 3 and 11; BOUND_ZOO B001, B003, B004", "quote 1/6 with its log-log shape", "open", "verified")
add("MCGA05", "conflict", "Illogical", "The dump says we do not even know the exact order of magnitude for any k >= 3. The coarse order N^(1-o(1)) is known from Behrend; what is open is the fine log-power in N exp(-c (log N)^alpha). The dump conflates two levels of the question.", "google-ai-search/FIDELITY.md row 2; ATLAS.md sec 1.1; BOUND_ZOO B008", "state the coarse and fine split wherever the dump is quoted", "open", "derived")
add("MCGA06", "blindspot", "Weird", "The integer-dimension ripple: the optimal Behrend dimension d*(N) = sqrt(2 ln N / ln 2) is a real number but the construction needs an integer d, so the rounding leaves a bounded log-periodic correction psi(sqrt(log N)). If psi has no limit then no smooth Hardy-field formula can satisfy r_3(N)/f_3(N) -> 1, which would make #142 false as stated. A new lead, not an established result.", "google-ai-search/IDEAS.md A3; google-ai-search/FIDELITY.md row 18; HYPOTHESES.md T4 and Q1", "compute the Behrend and annulus size for every integer (d,M) with M^d <= N and look for periodic structure in the residual", "open", "reported")
add("MCGA07", "gap", "Opposite", "The optimal constant can be attacked constructively rather than by comparing constructions: maximise the entropy of a digit distribution on [0,1] subject to a fixed second moment, where the sphere is the unique L^2 optimum. This is an infinite-dimensional convex programme and no bound in BOUND_ZOO uses it.", "google-ai-search/IDEAS.md A4; google-ai-search/FIDELITY.md row 19", "solve the finite-dimensional version for small d and compare the constant with 2.219010", "open", "reported")
add("MCGA08", "gap", "Distorted", "The dump's reading of Elsholtz-Hunter-Proske-Sauermann 2024 - truncated-Gaussian digit weights, thickened annuli and asymmetric carry control - is a concrete search space for better constants, not a description of what the atlas currently tracks.", "google-ai-search/IDEAS.md A5; BOUND_ZOO Elsholtz rows", "search digit-weight vectors for d <= 8 and M <= 64 and compare with the uniform sphere", "open", "reported")
add("MCGA09", "problem", "Opposite", "The monster hybrid: strengthen a Sum-of-Squares or Lasserre relaxation of r_3(N) with sliding-window local-density constraints and shell-symmetry constraints so that the pseudo-expectation is forced to discover Behrend's shell. Its first rung (linear LP plus all local windows) is already computed in this atlas and is NOT tight at many N <= 30, with gaps of +0.67 to +1.0; the Lasserre rung is the real target.", "google-ai-search/IDEAS.md section C; lab/EXPERIMENTS_2026-11-30.md E3; lab/out/experiments*.json", "solve the level-2 and level-3 Lasserre relaxation for N <= 20", "open", "computer-assisted")
add("MCGA10", "concern", "Weird", "The dump's 25 brand-new formalizable open problems are formalizable but none is a theorem, and three are already non-trivial or already covered here: the twin-set object is trivial unless the two sets are disjoint, the LP and SoS integrality gap is already tracked as H01 and M09, and the monster hybrid's first rung is already computed. A reader who takes the 25-problem headline at face value overstates the frontier.", "google-ai-search/IDEAS.md section B; lab/EXPERIMENTS_2026-11-30.md E2 and E3", "keep the count but always mark formalizable against proved", "open", "derived")
add("MC14", "bug", "Meta", "SOURCES.md carried TWO source rows under each of the identifiers S41 through S48: one block from the Google-AI-dump mine and one pre-existing block (555tery, Bienia et al, Kravitz, Yi-Gill-Bu, O'Bryant, Neon 4, Brown-Freedman, Codex). Eight identifiers each meant two different sources, and CLAIMS.md ADL1 to ADL3 and research_notes 92_cross_model_dedup.md XG1-C-181 both cite S46, S47 and S48 for the pre-existing block. Fixed by renumbering the dump block to S49 to S56 and restoring ascending order: 56 rows, 56 unique identifiers, maximum S56.", "SOURCES.md rows 41-62; git show f6813bd -- SOURCES.md; CLAIMS.md ADL1 to ADL3; research_notes/Erdos 142 Opus research dossier/92_cross_model_dedup.md XG1-C-181", "add a uniqueness test for the source spine to lab/tests", "fixed", "verified")
add("MC15", "gap", "Meta", "google-ai-search/DIGEST.md states that the dump adds the FINDINGS rows GA01 to GA10 to this atlas, and the seven generated white-paper formats repeat the claim, but FINDINGS.tsv never contained a single GA row; lab/experiments_2026_11_30.py cites GA06, GA07 and GA09 as if the register existed. A documented register that was never created is a dangling cross-reference and it propagated into the published pack. GA01 to GA10 now exist in scripts/gen_tables.py.", "google-ai-search/DIGEST.md line 18; white-paper/ERDOS_142_ATLAS.md line 1632 and the six sibling formats; lab/experiments_2026_11_30.py lines 6-7; FINDINGS.tsv had no GA rows before this change", "add a test that every identifier cited in prose exists in the register it names", "fixed", "verified")
add("MC16", "gap", "Meta", "The two portals that commit f6813bd announced (the Fekete obstruction and the opposite regime N bounded in terms of k) and that google-ai-search/IDEAS.md section D presents as delivered were never written to PORTALS.csv: that file has not been modified since the initial commit 25c8b6b. The grok seat's positional-games request GR44 is missing for the same reason.", "git log -- PORTALS.csv shows only commit 25c8b6b; google-ai-search/IDEAS.md section D; FINDINGS GR44", "add the missing portals; they are now present in scripts/gen_tables.py", "fixed", "verified")
add("MC17", "conflict", "Distorted", "CONSTANT CONVENTION CONFLICT. The dump's Behrend constant 2 sqrt(2) = 2.828 and its EHPS constant 2.667 are BASE-2 coefficients; this atlas's 2.3548, 2.220039 and 2.219010 are NATURAL-LOG coefficients. The two conventions differ by the factor sqrt(ln 2) = 0.8325546111576977 and the conversion is exact: 2 sqrt(2 ln 2) = 2.3548200450309493 (natural) and 2 sqrt(2 ln 2)/sqrt(ln 2) = 2 sqrt(2) = 2.8284271247461903 (base 2); 2.667 * sqrt(ln 2) = 2.220423, which is EHPS 2.220039 to the dump's rounding. google-ai-search/FIDELITY.md row 6 calls the dump's 2.667 correct but superseded without noting the convention, so reading 2.667 against 2.219010 suggests a 20 percent improvement where the real gain is 0.001 (2.220039 -> 2.219010).", "google-ai-search/FIDELITY.md row 6; google-ai-search/INDEX.md block 05 and the final block; BOUND_ZOO B008 and B050; the conversion was verified in double precision", "record the convention beside every constant and state the base in every quoted form", "open", "verified")
add("MC18", "error", "Illogical", "MIS-CITATION. The dump cites arXiv:2302.07211 for the Elsholtz-Hunter-Proske-Sauermann lower bound with the 2.667 constant. arXiv:2302.07211 is The Kelley-Meka bounds for sets free of three-term arithmetic progressions by Thomas F. Bloom and Olof Sisask, Ess. Number Th. 2 (2023) 15-44, a 2023 exposition of Kelley-Meka that PREDATES EHPS. The EHPS paper is arXiv:2406.12290, so the dump's headline constant has no source in its own citation list.", "google-ai-search/INDEX.md block 02 (URLs, lines 20-53); arXiv:2302.07211; arXiv:2406.12290; SOURCES.md S15 and S52", "quote 2406.12290 for 2.667 and 2302.05537 for Kelley-Meka", "open", "verified")
add("MC19", "error", "Illogical", "The dump states that SAT solvers hit a computational wall around N = 123 and that the whole range 10^2 <= N <= 10^22 is computationally blind. Exact values of r_3 are tabulated to N = 211 and verified DRAT and LRAT proofs are released for the r_3(212) search, so the wall is at least N = 212, not 123. The blind range is smaller by about ninety in N.", "google-ai-search/INDEX.md blocks 41 and 37; OEIS A003002; arXiv:2606.04016 (FINDINGS GR56)", "quote 212 as the certified frontier", "open", "verified")
add("MC20", "conflict", "Distorted", "NAME COLLISION INSIDE THE DUMP. Twin sets means mutual-blindness pairs with the cross-insulation constraints 2B against A+A and 2A against B+B both empty in block 29 object 6, but the batch-2 summary and Option C use twin for merely disjoint 3-AP-free pairs (object 24). These are different extremal problems with different optima - this atlas's own first experiment gives 16 versus 20 at N = 24 - so any citation of the twin-set result must fix which object is meant.", "google-ai-search/INDEX.md blocks 29, 33 and 37; google-ai-search/IDEAS.md section B; lab/EXPERIMENTS_2026-11-30.md E2", "name the two objects separately", "open", "derived")

add("MC21", "error", "Illogical", "The Google-AI dump's r_3(20) witness {1, 2, 4, 5, 10, 11, 13, 14, 20} is NOT 3-AP-free: it contains (2, 11, 20), since 2 + 20 = 22 = 2*11. The VALUE r_3(20) = 9 is correct (OEIS A003002), but the witness offered as evidence is invalid and therefore cannot support the dump's headline Klein-bottle claim. The other 12 witnesses the dump prints, for N = 14, 26, 27, 28, 29, 30, 31, 32, 36, 40, 41 and 42, were re-checked and are each both 3-AP-free and of the claimed size, and each claimed value matches the OEIS b-file.", "google-ai-search/INDEX.md blocks 21, 23 and 25; the 13 printed witnesses re-checked against the OEIS A003002 b-file at opus-dossier/data/b003002.txt", "replace the invalid witness; keep 9 as the value", "open", "verified")
add("MC22", "bug", "Distorted", "The dump's Klein-bottle computation is internally inconsistent. It DEFINES the twisted progression as (2N+2) - (a+c) = 2b but COMPUTES it with 2(N+2): at N = 20 that is 44 instead of 42. Its claimed twisted progression (10, 14, 20) survives neither constant: under 2N+2 = 42 the reflected pair (10, 14) becomes (11, 7) with midpoint 9, which is absent from the set, and under 44 the equation yields the degenerate triple (2, 14, 14) whose midpoint equals an endpoint. Under the correct constant the witness IS Klein-bottle-invalid, but through genuinely different triples: (2, 10, 20), (4, 14, 10), (5, 13, 11), (1, 14, 13) and (14, 4, 20). The conclusion may survive; the argument does not.", "google-ai-search/INDEX.md block 28 (definition at lines 1578-1614 and the live computation 2.2.1); the reflection x -> N+1-x applied to (2, 20) gives (19, 1) with midpoint 10", "recompute r_3^KB with the defined constant 2N+2 and require the midpoint to differ from both endpoints", "open", "verified")

# These records reproduce the original Google-mine rows. The later MCode
# reconstructions above keep their own IDs so both versions remain addressable.
with (ROOT / "google-ai-search" / "FINDINGS.tsv").open(encoding="utf-8", newline="") as source:
    for row in csv.DictReader(source, delimiter="\t"):
        classification = {"GA11": "blindspot", "GA12": "problem"}.get(row["id"], row["class"])
        add(row["id"], classification, row["zone"], row["finding"], row["evidence"],
            row["next"], row["status"], row["label"])

# --- Neon 4 Wave 4 transcript audit rows (NT), imported from the seat dossier ---
add("NT01", "error", "Distorted", "The transcript writes exp(-2 sqrt(2) sqrt(ln N)) = 2.8284 for Behrend 1946 and exp(-2.667 sqrt(ln N)) for EHPS 2024, conflating base-2 and natural logarithms. The base-2 constants are 2 sqrt(2) = 2.828427 and 2 sqrt(log2(24/7)) = 2.666539; in natural-log exp(-C sqrt(ln N)) units Behrend is 2 sqrt(2 ln 2) = 2.354820, EHPS is 2 sqrt(ln(24/7)) = 2.220039 and 555tery 2026 is 2 sqrt(ln(250/73)) = 2.219010.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T01; independently re-derived by seat MC17, which verified the conversion factor sqrt(ln 2) = 0.8325546111576977 in double precision", "quote the natural-log constant with the natural-log form", "open", "verified")
add("NT02", "error", "Distorted", "The transcript places the Cantor-to-Behrend crossover at N = 4.7 x 10^22 and estimates r_3(10^4343) as 10^4227 using 2.667. Exact integer Kronecker DP shows true Behrend sphere slices first beat Salem-Spencer at (d, m) = (11, 14), N = 27^11 = 5.56 x 10^15, and at N = 10^4343 the natural-log constant 2.22 gives 10^4247.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T02 (probe_behrend_horizon.py, cross-checked by an independent dict DP)", "replace the crossover and the horizon estimate", "open", "verified")
add("NT03", "error", "Illogical", "The transcript repeatedly states r_3(100) = 30, that nobody knows r_3(150), and that the computational wall is at N = 100 to 123. OEIS A003002 gives r_3(100) = 27, r_3(123) = 32, r_3(150) = 35, and exact values are known through r_3(211) = 43, with r_3(212) in {43, 44}.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T03; OEIS A003002 b-file opus-dossier/data/b003002.txt; independently re-derived by seat MC19", "quote 27, 35 and the certified wall at 212", "open", "verified")
add("NT04", "error", "Distorted", "The transcript differentiates g(d) = d ln 2 + 2 ln N / d and then multiplies by d inside the exponent to claim a non-vanishing O(1) dimension-rounding wobble. There is no extra factor of d: g(d) is already the total negative exponent of 2^(-d) N^(-2/d), so the quadratic rounding loss is Theta(1/sqrt(ln N)) and vanishes asymptotically.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T04 (matching HYPOTHESES P3C and C14)", "keep the ripple as a lead but with the corrected vanishing rate", "open", "derived")
add("NT05", "error", "Distorted", "The transcript claims L^p balls with 1 < p < infinity fail to beat p = 2 because the volume-versus-shell exponent gives d/dp (p/2) = 0, hence p = 2. The derivative of p/2 with respect to p is 1/2, not 0. The true split is at p = 2: for integer p the shell count scales as d M^p giving exponent 2 sqrt(p ln 2) sqrt(ln N), minimised at p = 2; for fractional p in (1, 2) a shell thickness below c_p M^(p-2) is required and the shell count d M^2 is invariant, so p = 2 cannot be beaten.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T05", "correct the L^p argument in any quarry of this transcript", "open", "derived")
add("NT06", "gap", "Distorted", "The transcript states Raghavan 2026 proved N exp(-c (log N)^(1/6)) cleanly and omits 555tery 2026, Kiral 2026 and OpenAI 2026. Raghavan's shape carries a loglog loss, N exp(-c (log N / loglog N)^(1/6)); Kiral claims to remove the loglog factor but is an unverified AI preprint; 555tery improves the construction constant to 2 sqrt(ln(250/73)) and is proof-checked; openai/math proves exp(-c (loglog N)^(1+eta)) for all k >= 3 while its (log N)^(eps_k) headline stays paper-only.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T06; BOUND_ZOO B001, B002, B050, B028", "always pair the exponent with its loglog shape and its label", "open", "verified")
add("NT07", "bug", "Distorted", "The transcript claims the Klein-bottle violation at N = 20 is 2(22) - (10+14) = 20 = 2(10), but that equation repeats a = b = 10 and never uses 20. The true forbidden Klein-bottle triple inside the set is (4, 14, 10), since 4 + 10 + 2(14) = 42 = 2(20) + 2. The companion claim that palindromic optimal sets at N = 30 and N = 41 self-destruct on their own mirror images is false: exact computation gives r_3^KB(30) = 12 = r_3(30) and r_3^KB(41) = 16 = r_3(41), with the canonical Cantor crystal surviving intact because the central bulk is empty.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T07; independently re-derived by seat MC22, which lists all five Klein-bottle triples in the transcript's own witness under the correct constant 2N+2 = 42: (2, 10, 20), (4, 14, 10), (5, 13, 11), (1, 14, 13) and (14, 4, 20)", "recompute the Klein-bottle curve with the defined constant and a non-degenerate midpoint", "open", "verified")
add("NT08", "error", "Distorted", "Assorted counting slips in the transcript: the table for N = 10 lists the value 4 beside the five-element set (1, 2, 4, 5, 10); the palindrome pairs at N = 40 are said to sum to 41 when they sum to 40 with 40 alone at the end; and d! is asserted to be exp(sqrt(log N) loglog N) when Stirling on d = sqrt(log N) gives exp((1/2 + o(1)) sqrt(log N) loglog N).", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T08", "correct the counts", "open", "verified")
add("NT09", "error", "Illogical", "The transcript describes FormalConjectures/142.lean as using an existential quantifier over f. The file actually defines erdos_142.answer as a sorry, omits 3 <= k so that k in {0, 1, 2} is degenerate, and carries a stale research-open category tag on erdos_142.variants.lower.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T09; SOURCES.md S06; FORMALIZATION.md S01 to S03", "describe the file as it is", "open", "verified")
add("NT10", "conflict", "Illogical", "The transcript's Layer 13 suggests Cohen forcing or large-cardinal independence for the truth value of the r_3 asymptotics, while its Levels 8 to 9 concede that Shoenfield absoluteness forbids forcing from changing arithmetical statements. Every asymptotic statement about computable r_k(N) with a computable or elementary f_k(N) is arithmetical and therefore absolute across forcing extensions and inner models; unprovability in ZFC is not forcing independence.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T10", "keep the speculation labelled; the arithmetical form is already noted in the transcript", "open", "verified")
add("NT11", "error", "Illogical", "The transcript states that verifying 3-AP-freeness in AC^0 is an OR of conjunctions x_a AND x_b AND x_c. The polarity is inverted: accepting a 3-AP-free indicator vector is a conjunction of 3-CNF clauses over all triples, while the OR of the conjunctions detects the complement language, namely sets containing a 3-AP.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T11", "correct the circuit description", "open", "verified")
add("NT12", "blindspot", "Unknown", "The transcript calls object #20, the monotone-3-AP-free permutations r_3^perm(N), completely unstudied. Three-term-progression-free permutations of [N] were proved to exist for all N by a recursive parity split in Davis, Entringer, Graham and Simmons (1977), On permutations containing no long arithmetic progressions, Acta Arithmetica 34(1):81-89.", "neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md T12", "cite the 1977 paper; the object is a rediscovery, not a discovery", "open", "verified")

add("REG01", "bug", "Meta", "The committed BOUND_ZOO.csv was not a fixed point of scripts/gen_tables.py: regeneration adds MCB08-MCB11 (4 rows) that were present in the generator but absent from the register. CI regenerates before hashing, so the drift was invisible to the manifest test.", "git diff BOUND_ZOO.csv, 2026-12-01; scripts/gen_tables.py MCB08-MCB11", "commit the regenerated register; add a CI git-diff fixed-point step", "fixed", "verified")

# Grok deposited this round separately while other seats had the generator open.
for seat_table in ("grok-google-ai-findings.tsv", "grok-tsotchke-findings.tsv"):
    with (ROOT / "seats" / seat_table).open(encoding="utf-8", newline="") as source:
        existing_by_id = {row[0]: row for row in F}
        for row in csv.DictReader(source, delimiter="\t"):
            # Keep the original seat report as the historical record of the handoff.
            if row["id"] == "GR121":
                row["finding"] = ("Prior-art correction (E03). Corrects: MCB05, MC02, GR106. The 52 numeric entries "
                                  "in the MCode cyclic sweep agree with OEIS A304884. Grok separately computed "
                                  "11, 12 and 13 at periods 53, 59 and 61, also present in that sequence. "
                                  "The archived OEIS table covers periods 1 through 79. The MCode attempt at 177 returned null.")
                row["evidence"] += "; erdos142-opus-computation/delta_d2rb/oeis/b304884.txt; ACAP1"
            if row["id"] == "GR196":
                row["status"] = "fixed"
                row["next"] = "Closed by the verified paper rebuild: exported GR171 matches the source, and GR203 records the stronger 26-site bound."
                row["evidence"] += "; scripts/verify_academic_pack.py; white-paper/INDEX.md"
            fields = tuple(row[key] for key in ("id", "class", "zone", "finding", "evidence", "next", "status", "label"))
            original = existing_by_id.get(row["id"])
            if original is None:
                F.append(fields)
                existing_by_id[row["id"]] = fields
            elif original != fields:
                raise ValueError(f"Conflicting canonical and Grok records for {row['id']}")

add('MC23', 'issue', 'Meta', 'At the historical A24 audit the embedded Neon PNG triggered a credential-pattern match. The renderer now references separate images. Synthetic controls verify that scanners still report genuine token patterns in text and in Unicode-named files.', 'repo-checklist/AUDIT.md; scripts/test_repo_checklist.py; neon4-dossier/paper/render_paper.py', 'replay the scanner controls and retain the historical finding', 'fixed', 'verified')

add("MC24", "conflict", "Distorted", "The Klein-bottle claim is now settled in both directions. COMB-040 recomputes r_3^KB(N) exactly for N = 1..24 by two independent routes (a pure-Python bitmask branch and bound and a HiGHS integer programme) with 0 disagreements and 0 witness failures: r_3^KB(20) = 8, so the dossier's VALUE is right, and r_3^KB(N) = r_3(N) for N = 1..19, so the identity it claims on the range it lists does hold. What is wrong is the witness it offers - it contains (2, 11, 20) - and the argument it builds on it, which uses 2(N+2) = 44 where the rule is defined as 2N+2 = 42 and which names a degenerate triple. The claim also labels a 19-number list as the range N = 1..22, so it is three entries short. This closes the open conflict MCC12.", "mega-atlas research/runs/COMB-040_erdos142_variants (commit cb6b6cc); BOUND_ZOO MCB08; seats/CONFLICTS.tsv MCC12; MC21, MC22", "cite the computed curve, not the dossier's witness", "fixed", "computer-assisted")

# --- Neon 4 CLAIMS.md claims registered on 2026-12-01 (C07, C09-C12, C17, C24) ---
add("NE07", "gap", "Creepy", "Neon4 C07: exact s_3(1..36) (s_3(16)=4, s_3(36)=8) and s_4(1..22); no holes in the maximal 3-AP-free size spectrum for N<=25.", "neon4-dossier/CLAIMS.md C07; lab/probe_opposite_duals.py; Neon verify_all_probes", "replay the 1..36 witness checks in the canonical lab", "open", "computer-assisted")
add("NE09", "gap", "Creepy", "Neon4 C09: certified affine-L-cut LP dual upper bounds at N=40 (r_3(40)=15) are non-monotonic in L: 26.67 for L in {3,4,5}, 22.67 at L=9, 24.00 at L=14.", "neon4-dossier/CLAIMS.md C09; P1D exact Fraction duals", "compare with the Astra SA/PSD ladder", "open", "computer-assisted")
add("NE10", "gap", "Weird", "Neon4 C10: the exact partition function Z_N(z), N=1..24, is log-concave and unimodal (0 failures), non-real-rooted, with complex Lee-Yang zeros approaching the positive real axis (min distance 0.397 -> 0.153).", "neon4-dossier/CLAIMS.md C10; P2A; roots tagged numerical_approximation", "replay the coefficients against 2^N enumeration", "open", "computer-assisted")
add("NE11", "blindspot", "Weird", "Neon4 C11: the extremizer space E_3(N), N=1..38, breathes between crystals (degree 1-2) and glassy plateaus (degree up to 232), shatters into up to 15 disconnected 2-swap basins at N=29, and has overlap gaps {9,10} at N=31 and {5,6,7} at N=37.", "neon4-dossier/CLAIMS.md C11; P2B", "replay the 2-swap basin decomposition", "open", "computer-assisted")
add("NE12", "concern", "Creepy", "Neon4 C12: pre-asymptotic spectral inversion at N in {14,20,26,32,36,38}: true extremizers have 6.6-17.2% lower additive energy E(A)/|A|^3, 22-25% higher doubling K(A), and 18-23% lower max non-DC Fourier bias than same-size random subsets.", "neon4-dossier/CLAIMS.md C12; P2C; DFT/Gowers numerical", "test the opposite direction on the same E_3(N) ensemble", "open", "computer-assisted")
add("NE17", "gap", "Distorted", "Neon4 C17: beta_3(14..18)=6/19; beta_4(7..10)=6/11, so beta_4(9)=beta_4(10)=6/11 is now registered (RZ 2009 v2 stops at D=8); beta_5(6)=11/17; beta_6(1..4)=5/6,4/5,4/5,4/5. RZ 2009 v2 already has k=3 to D=17, k=4 to D=8 and k=6 to D=4.", "neon4-dossier/CLAIMS.md C17; results/beta_exact_rust.jsonl; RZ 2009 v2", "independent replay of beta_4(9,10)", "open", "computer-assisted")
add("NE24", "gap", "Distorted", "Neon4 C24: exact positional k-AP game thresholds: k=4 Breaker-first 17; k=5 Maker-first >23; first exact Avoider-Enforcer k=3 has odd-parity non-monotonic drops at N=5->6 and 6->7, stabilizing at N=8; Waiter-Client k=3 threshold N=8.", "neon4-dossier/CLAIMS.md C24; rust/wave3_sat4_games.rs; results/wave3_positional_games.jsonl", "replay the bitmask minimax", "open", "computer-assisted")

# --- Astra lab results landed 2026-12-01 (entropy tail, PSD cut, packing, Lasserre2, golden ratio) ---
add("AX01", "blindspot", "Creepy", "Independent C++ replay of the N=58,59 log-concavity failure (Astra astra_entropy_tail): at N=58, c17=34,226, c18=187, c19=2, so c18^2=34,969 < c17 c19=68,452; at N=59, c17=85,112, c18=500, c19=4, so 250,000 < 340,448. No sets of size >=20. This refutes universal log-concavity for the 3-AP-free independence polynomial; it does not decide unimodality.", "lab/astra_entropy_tail/README.md; count.cpp SHA-256 27258eced5ac9f038a5a8dd36e7ebda51e10ade5c0f55a9f121160ffe9da32b2; result.txt digest 1fbb9c9375a67c79c77fdb15a06306a5e38788b4ae4f31f2615bf86301e00f4a", "test unimodality; extend the coefficient tail", "open", "computer-assisted")
add("AX02", "gap", "Uncanny Valley", "Center-weighted PSD cut at 15 sites: 25/3 <= G(15) <= 433/51, interval width 8/51 (previous width 1/2). The upper certificate uses 114 positive multipliers over 120 columns (certificate SHA-256 017e875fd5544800465fa71528bb9d73a6cf07e0300331d90a4cee987f138a0a); a modular construction gives G(N) >= N/2 + N/(2q), q the least odd integer > floor((N-1)/2), hence liminf (G(N)-N/2) >= 1, refining the uniform (N+1)/2 bound. The upper window remains N/2+O(sqrt N) and the density still tends to 1/2.", "lab/astra_psd_cut/README.md; lab/astra_psd_cut/verify.py (runtime replay 2026-12-01)", "push the upper certificate past N=15; check historical priority", "open", "computer-assisted")
add("AX03", "conflict", "Weird", "Balanced two-colour packing census (Astra astra_packing; all k=3..5, N=1..16; 3,667 maximizer/window combinations): at N=16, k=3 has max_red=8, 14 optimal red sets, least_best_blue=5, two-colour max union=14; k=4 has 10/45/5/16; k=5 has 13/4/3/16. The balanced maxima for the dump's #24 and #6 first differ at N=6 (3 vs 2), so the two formulations are not the same finite object.", "lab/astra_packing/expected.txt; lab/astra_packing/check.py (runtime replay 2026-12-01)", "identify which formulation the dump intends; extend N", "open", "computer-assisted")
add("AX04", "gap", "Unknown", "Degree-four (order-two) Boolean moment upper bounds (Astra astra_lasserre2): N=17 upper 40007124496144471/5000000000000000 = 8.0014249 (per site 0.470672) against exact r3(17)=8; N=19 upper 41311698349313621/5000000000000000 = 8.2623397 (per site 0.434860) against exact r3(19)=8. The N=17 certificate is within 0.0015 of the integral optimum; neither bound decides the asymptotic density.", "lab/astra_lasserre2/block.json and block19.json; lab/astra_lasserre2/check.py (runtime replay 2026-12-01)", "tile the 19-site block into a global bound; test the 1/2 barrier", "open", "computer-assisted")
add("AX05", "conflict", "Bizarre", "The two golden-ratio predicates in the dump (object 19) define distinct hypergraphs: the floor-offset model forbids (1,3,4) and allows (1,3,6), while the tolerance-one model does the opposite; they first differ at N=4 (floor-offset optimum 2, tolerance optimum 3). At N=32 the floor-offset maximum is 10 (one set) and the tolerance maximum 11 (133 sets). Neither asymptotic density is determined.", "lab/astra_transcript_models/README.md; golden_ratio.tsv; check.py (runtime replay 2026-12-01)", "state which predicate the dump intends; study both asymptotics", "open", "computer-assisted")

add("AX06", "gap", "Weird", "beta_3(27) = 2/7 exactly: every legal word on steps 1..27 has 7|w|_1 - 2|w| <= 30, and the period-28 word with occupied residues {0,1,3,4,9,10,12,13} attains density 2/7. The two maximizing period-28 orbits are 0000000000000011011000011011 and 0000010001100010000010100101; multiplication by 23 mod 28 relates them, and every maximizing shift-invariant measure is a convex combination of their uniform measures.", "lab/astra_cyclic27/README.md; strict_prefix.py (79,685 words, level 63 empty, max score 30, hash d6085559b48b54dbf7773c01fbd529e3baa638af632d00caa644788805093e73); orbits.py (2,218 vertices, 1,693 edges, 56-cycle core, hash 00c987f38adcc8c3eb41f9cbd560381c75e90fc206eefa76ee1c5dab1d08f813)", "historical priority of the cutoff value and the orbit classification is unverified", "fixed", "computer-assisted")

add("AX07", "problem", "Uncanny Valley", "Round-2 Sherali-Adams (all rows of degree <=2 on the 3-AP hypergraph) is the first linear relaxation to break the 1/2 density barrier: at N=16 the exact integer certificate gives SA_R2(16) <= 8000009/1000000 = 8.000009 (per site 0.50000056, still >=1/2); at N=17 it gives SA_R2(17) <= 20715833/2500000 = 8.2863332 (per site 0.48743136, strictly <1/2). The break persists and deepens: N=18 gives 43538257/5000000 = 8.7076514 (0.48375841/site) and N=19 gives 22829073/2500000 = 9.1316292 (0.48061206/site). The verifier is zero-float integer arithmetic; runtime replay 2026-12-01. The asymptotic density and the all-N threshold are open.", "neon4-dossier/lab/results/sa_round2_cert_N16.json; N17.json; N18.json; N19.json; neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half", "compute SA_R2 for N=20..30; the limit and the 5-tier hierarchy are AX12", "open", "computer-assisted")
add("AX08", "gap", "Meta", "Lean fence audit (scripts/lean_sorry_fence_audit.py): 33 Lean files; 22 in the proved tier with 193 theorems and 0 sorries; 7 fenced open/draft files with 22 sorries; 0 axioms, 0 admits, 0 native_decide; 0 violations. Every sorry is now inside a named fence, and the proved tier is sorry-free.", "scripts/lean_sorry_fence_audit.py (runtime output 2026-12-01); lean/ tree", "keep the fence list in CI; finish or retire the 7 drafts", "fixed", "verified")
add("NOV01", "issue", "Meta", "Novelty gate (scripts/novelty_check.py, 9 prior-art rules; 5 files scanned): 4 flagged lines. GA16 is a false positive (the line says 555tery's 2.219010, but the rule's allow-window misses it). B047 is a real E04 error (counts extend A262347 while A262347 reaches 140); fixed in the generator. Neon C17/C18 are priority-language flags against RZ 2009 and Csajbok-Nagy (E01/E05), left visible in the seat file. The gate exits 1 under --strict, as intended.", "docs/NOVELTY_CHECKLIST.md; scripts/novelty_check.py (runtime 2026-12-01)", "add the gate to CI; fix the GA16 allow-window false positive", "open", "verified")

add("AX09", "gap", "Unknown", "Conditional on Raghavan's 1/6 upper bound, the ratio separation has positive upper density: for every epsilon>0 there is a fixed j in {3..64} with upper density of {N: r_j(N)/r_{j+1}(N) <= epsilon} at least 1/62. With Kelley-Meka 1/12 the bound is 1/4094 and j<=4096; with Bloom-Sisask 1/9 it is 1/510 and j<=512. The argument is pigeonhole on the product r3/r_m; it gives neither a full limit nor a named j.", "neon4-dossier/notes/RATIO_SEPARATION_NOTE.md; lab/RATIO_NOTE.md; Raghavan arXiv 2603.27045", "identify j along a subsequence; ask Bloom/Raghavan about priority", "open", "derived")
add("AX10", "issue", "Unknown", "Raw De Bruijn memory wall at D=27: |V|=I3(54)=2,353,123,228 and |E|=I3(55)=3,183,508,708, so a dense CSR plus Bellman-Ford needs about 50.38 GB (46.92 GiB) and a hash-indexed Rust solver about 88 GB, not the 16-30 GB originally estimated. The 8 GB and 4 GB allocation failures are expected. Exact beta_3(27)=2/7 was then proved by the strict-prefix theorem, not by the memory-heavy solver.", "neon4-dossier/notes/BETA_DECAY_AND_D27_MEMORY_ANALYSIS.md; lab/out/beta3_D27_attempts.md; lab/astra_cyclic27/README.md", "use the estimate for a raw D=28+ run; the strict-prefix method bypasses it and reaches D=51 (AX11)", "fixed", "derived")

add("AX11", "problem", "Weird", "The strict-prefix method extends the exact cutoff ladder: beta_3(28)=8/29; beta_3(29..36)=10/37; beta_3(37)=beta_3(38)=10/39; and beta_3(39..51)=3/13 exactly. The cutoff-39 certificate gives 13 f_39(n) <= 3n + 85 (11,481,450 histories; 11,503,082 verified inequalities), and the period-52 word attains 3/13. D=52 is the first unresolved cutoff. The method bypasses the raw De Bruijn memory wall (AX10). Priority is unverified.", "lab/astra_prefix_density/check.py --verify (Python); lab/astra_prefix_crosscheck/check.cpp (C++); lab/astra_prefix_crosscheck/cutoff39.md; lab/astra_prefix_crosscheck/cutoff39.tsv", "close D=52; push to D=53+; independent replay", "open", "computer-assisted")

add("ABDY1", "error", "Illogical", "The one-deletion reading of the opposite regime is false at the boundary: at N=7,k=4 the step-one intervals share site 4, but the progression 1,3,5,7 misses it, so two deletions are necessary. Exact values for 1<=N<=2k: r_k(N)=N for N<k; N-1 for k<=N<=2k-2 (2k-N maximizers); N-1 for N=2k-1 with k odd (1 maximizer); N-2 for N=2k-1 with k=2m (3m(m+1)/2 maximizers); N-2 for N=2k (ceil(k/2)^2 maximizers). This replaces the earlier 'k>=ceil((N+1)/2) => N-1' claim at the boundary.", "seats/astra-short-intervals.md; lab/astra_boundary/check.py (2,544 interval/length pairs, 99 stored values)", "keep the boundary table separate from the clean interior theorem", "fixed", "computer-assisted")
add("ACMP1", "problem", "Weird", "The complement of a maximum 3-AP-free set can contain different numbers of ordinary triples at the same N: at N=7, the maximizer {1,2,4,5} has 0 complement triples and {1,2,6,7} has 1; at N=39 the range is 102..118 over 307 maximizers, and at N=40 it is 110..113 over 20. The identity T(A^c)=T-sum_{v in A}d(v)+sum_{{u,v} in A}d(u,v) explains the variation; the asymptotic finer-scale variation is open.", "lab/astra_complement/README.md; lab/astra_complement/census.tsv; lab/astra_complement/count.py --verify", "extend the census; study the asymptotic variation", "open", "computer-assisted")
add("AX12", "problem", "Uncanny Valley", "The round-2 Sherali-Adams bound transfers to the limit: subadditivity plus Fekete gives lim SA_R2(N)/N = inf_n SA_R2(n)/n <= 22829073/47500000 = 0.4806121 < 1/2, and the 19-block saving makes SA_R2(N) < N/2 for every N>=57. The distinct Boolean moment model has a certified limiting upper bound below 0.403162. These two upper bounds alone give no strict comparison of those two limits.", "neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md; neon4-dossier/lab/verify_sa_round2_certs.py; lab/astra_lasserre2", "locate the exact all-N SA_R2 threshold; compare with SoS4 at N=20+", "open", "derived")

add("TSFIT1", "gap", "Weird", "A 3-body simulated annealer plus greedy repair (an independent Python reimplementation of the Moonlab / quantum-quake annealing pattern, not the Moonlab binary) matches the exact r3(N) at 19 of 21 lengths N=20..40; it misses N=36 and N=37 (finds 13, exact 14). Every returned set is AP-free (checked directly). This is a heuristic baseline, not an exact solver, and says nothing asymptotic.", "lab/tsotchke_fit/run_fit.py; lab/out/tsotchke_fit.json; tsotchke/REPO_MAP.md", "test N=41..60; quadratize for the literal Moonlab QUBO API", "open", "computer-assisted")
add("TSFIT2", "gap", "Creepy", "Lee-Yang zero scaling: the closest zero distance to the positive real axis fits min_dist ~ 1.127 N^(-0.627), R^2=0.9988, over Neon's exact partition-function rows N=4..24. The zeros approach the positive real axis; this is a finite power-law fit, not a phase-transition proof. The all-N limit and the exponent are open.", "neon4-dossier/lab/results/probe_spinglass_fourier_games.json (P2A rows); lab/tsotchke_fit/run_fit.py; lab/out/tsotchke_fit.json", "extend the coefficient vectors to N=40+; test the exponent against 1/2 and 1", "open", "derived")
add("TSFIT3", "gap", "Meta", "The Tsotchke stack has 27 public repos (17 personal, 10 corporate), 492 KB of READMEs, mapped in tsotchke/FIT_MATRIX.tsv. The high-fit instruments are Eshkol (AD/optimization), Moonlab (annealing), QGTL (natural gradient), spin_based_neural_network (partition functions), and libirrep (SO(3)/spherical harmonics); the rest are engineering/verification or no fit. No repo proves an asymptotic, a limit, or a constant for r_k(N).", "tsotchke/REPO_MAP.md; tsotchke/FIT_MATRIX.tsv; GitHub API audit 2026-12-01", "run the Eshkol/QGTL variational experiment; test Moonlab at N=41..60", "open", "verified")

add("AX13", "blindspot", "Creepy", "The log-concavity failure of the 3-AP-free independence polynomial recurs at the next crystalline jump: at N=63 (r3 jumps 19->20), c_{r-2}=33,485, c_{r-1}=162, c_r=2, ratio 0.3919; N=64 ratio 0.4799; N=65 ratio 0.7323; N=66 passes. The failure window widens 0 (N<=57) -> 2 (58..59) -> 3 (63..65). The mechanism is a rigid 2-crystal shell pinching the sub-extremal coefficient. Single C++20 implementation; independent second-solver replay recommended.", "neon4-dossier/tsotchke-bridge/tail_logconcavity_probe.cpp; neon4-dossier/tsotchke-bridge/results/tail_logconcavity_58_66.csv; neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md TS-1", "independent replay of N=61..65; test unimodality", "open", "computer-assisted")
add("AX14", "gap", "Meta", "Five-kernel Lean audit of Neon4Erdos142: all 40 audited theorems pass lake build --wfail, VerifyAxioms, leanchecker --fresh, leanchecker-paranoid --fresh, leanexport (18,560,493 bytes), con-leche (3,043 decls), con-ron (3,043 decls) and nanoda (3,307 decls, one pretty-printer warning); 0 sorry, 0 custom axioms, 0 native_decide, 29/40 zero Classical.choice; NegativeTamperTest rejected with exit 1.", "neon4-dossier/tsotchke-bridge/results/neon4_six_kernel_audit.txt; neon4-dossier/tsotchke-bridge/verify_neon4_six_kernels.py; neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md TS-2", "keep the six-run audit in CI; extend to the fenced drafts", "fixed", "proof-checked")
add("AX15", "problem", "Uncanny Valley", "Eshkol exact-AD variational audit: at L=ln N=10,000 the Behrend dimension d*=169.86436, the AD derivative is 1.11e-16, and the second-order AD recovers the ripple coefficient 0.1020148/sqrt(ln N) -> 0 (GR97/NT04). On 1D Gaussian-tilted digits the uniform measure is the unique strict local minimum (grad 0, Hessian +357); at finite d=20 the optimum is a tiny tilt beta*=0.0024525 with objective 0.99575 -> 0.99473. Beating Behrend's 2.354820 requires 2D/4D geometric blocks (EHPS 2.220039, 555tery 2.219010), not 1D digit tilting.", "neon4-dossier/tsotchke-bridge/eshkol_behrend_variational.esk; neon4-dossier/tsotchke-bridge/results/eshkol_behrend_variational.txt; neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md TS-3", "extend the exact-AD audit to 2D/4D blocks", "open", "computer-assisted")
add("AX16", "concern", "Bizarre", "Moonlab/QGTL/MBL probe of H_3AP(N): half-chain entanglement of the extremizer state oscillates from 0 bits (product, N=5,14) through 1 bit (GHZ, N=4,9,20,24,26) to 5.07 bits (N=23, Schmidt rank 65); the Pal-Huse ratio approaches the GOE value 0.5307 (0.5333 at N=9, 0.5183 at N=10, 0.5366 at N=11), not MBL/Poisson; the Fubini-Study susceptibility peaks at N=9,11,12 (g_ss=28.83,22.67,21.40). This is an empirical spectral probe, not a theorem about r3(N).", "neon4-dossier/tsotchke-bridge/moonlab_qgt_mbl_3ap.py; neon4-dossier/tsotchke-bridge/results/moonlab_qgt_mbl_3ap.json; neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md TS-4", "extend N; test the GOE ratio and entanglement scaling", "open", "computer-assisted")

add("AX17", "problem", "Weird", "The cutoff-39 positive-prefix certificate closes the whole plateau: beta_3(D)=3/13 for every 39 <= D <= 51. The upper bound is 13 f_39(n) <= 3n + 85, verified on 11,481,450 histories and 11,503,082 transition inequalities with maximum label 85. A second bitwise length enumeration found the same sharp maximum and no surviving strictly positive word at length 243; the lower bound is the period-52 word with occupied residues 0,1,3,7,8,10,18,32,37,38,41,43. Every cyclic start and every step 1..51 is checked (2,652 comparisons); at step 52 the word fails, so D=52 is the first unresolved cutoff. Priority unverified.", "lab/astra_prefix_crosscheck/cutoff39.md; lab/astra_prefix_crosscheck/cutoff39.tsv; lab/astra_prefix_crosscheck/check.cpp", "close D=52; push to D=53+; independent replay", "open", "computer-assisted")

add("MC25", "problem", "Strange",
    "Under the four-distinct-terms convention, the optimum in H_4 is 32 of 64, independently confirmed by parity exhaustion. COMB-041 used SciPy/HiGHS for the finite group optimization and libirrep for separate representation checks. Its cyclic Z/4 control has optimum 3 of 4. At order 64 the abelian controls (Z/8)^2 and (Z/4)^3 have optima 28 and 36, on opposite sides of 32. In H_3 every increment has order dividing three and the full group is admissible.",
    "mega-atlas research/runs/COMB-041_tsotchke_attacks; MCB12, MCB13; AHEIS1, AHEIS6; original interpretation in atlas revision 02dd73e",
    "Determine the exact H_5 affine optimum within the published interval [42,44] (AHEIS4).", "open", "computer-assisted")
add("AMOON1", "problem", "Weird", "Of 21 pairs of sensors in [7], only sites 3 and 5 recover the complement triple count on all ten maximizing AP-free sets. The count is one exactly when their membership bits agree.", "lab/astra_moonlab/readout.c; lab/astra_moonlab/README.md", "historical priority unverified", "accepted", "computer-assisted")

add("ASEAM1", "problem", "Unknown", "All 1568 ordered sharp joins between the two distinct maximizing cutoff-27 orbits produce three to 32 forbidden crossing triples. Deletion-only optimal repair costs two to eight. Exactly 68 of all 3136 joins are legal.", "lab/astra_donor_replay/README.md; lab/astra_donor_replay/summary.json", "determine optimal connecting blocks when insertions are allowed", "accepted", "computer-assisted")

add("ACOEF1", "error", "Meta", "Failures of coefficient log concavity at 58, 59, 63, 64 and 65 are visible in the published coefficients through N=70 in A334187. A later verified example is 278 squared < 79166 at N=74. Worldwide priority remains unverified.", "docs/research/SCIENTIFIC_REVIEW.md; lab/atlas_review_20261130/validated.json; OEIS A334187", "retain historical claims with their source dates", "fixed", "verified")


add("RV01", "issue", "N-flow", "The three-term independence polynomial at N=74 has coefficients 79166, 278, 1 at degrees 20, 21, 22. The log-concavity deficit at degree 21 is 1882.", "lab/atlas_review_20261130/validated.json; docs/research/SCIENTIFIC_REVIEW.md", "Compare submaximal counts against additional independent enumerators.", "accepted", "computer-assisted")

add("RV02", "concern", "D-flow", "The cutoff-28 interval inequality 29 f_28(n) <= 8n + 136 follows from two bounded strict-prefix facts. The additive constant is attained at 41 sites.", "lab/atlas_review_20261130/StrictPrefix28.lean; lab/atlas_review_20261130/verify_cutoff28_bits.py", "Build a kernel-checked enumeration for the two finite premises.", "accepted", "computer-assisted")

add("RV03", "problem", "N-flow", "In the pure linear round-two model the objective is below N/2 for N=17 through 21 and every N>=27. Seven rational duals and interval restrictions give a limiting upper density of 0.4792844.", "lab/atlas_review_20261130/SA_BLOCKS.md; lab/atlas_review_20261130/verify_sa_blocks.py", "Determine the finite status at 22 through 26 or improve the limiting upper bound.", "accepted", "computer-assisted")

add("RV04", "problem", "N-flow", "All fractional covers by affine copies of block lengths 1,3,10,12,16,17,18,19,20 fail to certify below half density at lengths 22 to 26. Exact matching primal and dual values certify the obstruction.", "lab/atlas_review_20261130/verify_cover22_26.py; lab/atlas_review_20261130/cover22_26.json", "Check direct degree-three certificates on the remaining five lengths.", "accepted", "computer-assisted")

add("RV05", "gap", "D-flow", "The period-65 14-site witness survives through cutoff 64. The historical cutoff-39 upper of 3/13 was tightened at cutoff 52: 14/65 <= beta_3(52) <= 11/48 (NW6B1).", "lab/atlas_review_20261130/verify_witnesses.py; lab/astra_prefix_crosscheck/cutoff52-lower.md", "Determine the exact density at cutoff 52.", "open", "computer-assisted")

add("AHEIS1", "conflict", "Strange", "The H4 optimum is 32 of 64, with 832 distinct supports, 1664 rotation classes and 1792 reversal classes. An independent parity search excludes every 33-set. The equal-size abelian control has known maximum 36, giving an exact difference of four sites.", "lab/astra_heisenberg/README.md; lab/astra_heisenberg/check.cpp; Elsholtz-Pach 2020", "priority of the nonabelian optimum and matched interpretation remains unverified", "fixed", "computer-assisted")
add("AHEIS2", "blindspot", "Opposite", "For odd modulus, subtracting xy/2 from the central coordinate turns right-power progression hypergraphs into the abelian affine ones with the same number of sites. The modulus-four separation does not extend to odd moduli under this progression convention.", "lab/astra_heisenberg/README.md; lab/astra_heisenberg/OddCoordinates.lean", "other definitions of progression are different questions", "accepted", "derived")

add("AGR130", "error", "Distorted", "The two residual C13 and C18 issues in the round-seven audit have been corrected at source. 555tery obtained the coefficient 2.219010; the previous EHPS coefficient was 2.220039. The crossover 27^11 equals 5,559,060,566,555,523, about 5.56 x 10^15.", "google-ai-search/IDEAS.md; google-ai-search/DIGEST.md; NTB11; seats/grok-round7-report.md", "retain the dated GR130 observations and original transcript", "fixed", "verified")
add("AGRD1", "error", "Distorted", "The new 23-site rational dual yields limiting density at most 109452849/230000000, strictly below 0.47588196. The rounded decimal 0.47588195 is slightly smaller than this exact certified bound.", "grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N23.json; exact integer division", "use the rational or round outward in upper inequalities", "fixed", "derived")
add("AHEIS6", "conflict", "Opposite", "The abelian group (Z/8Z)^2 admits exactly 28 of 64 sites. An integer parity exhaustion excludes 29, independently of the earlier MILP. The Heisenberg maximum 32 falls between the abelian maxima 28 and 36.", "lab/astra_heisenberg/z8_square.md; grok-dossier/tsotchke-lab/results/py_group_4ap.out", "extension to other even moduli and historical priority remain unresolved here", "accepted", "computer-assisted")
add("AHEIS5", "blindspot", "Uncanny Valley", "The 42-site atlas configuration blocks all 114 additional projective points. Each of the 14 affine sections of the two published examples extends by its deleted plane points. Projective completeness therefore distinguishes the atlas witness from all those sections.", "lab/astra_heisenberg/projective.py; lab/astra_heisenberg/published_spectra.py; Edel and Landjev 2010", "historical priority or a classification of other complete 42-site configurations is unverified", "accepted", "computer-assisted")
add("AHEIS4", "error", "Distorted", "Edel and Landjev (2010), Theorem 7, prove the projective maximum 44. Their two examples yield 42 affine sites each after removing a two-site plane. The odd-modulus coordinate change transfers the affine interval [42,44] to the group model. A later text quotes 43 for the projective maximum.", "lab/astra_heisenberg/five.md; doi:10.1007/s10623-010-9398-4", "affine attainment of 43 or 44 remains unresolved by these examples", "fixed", "derived")
add("ASEED1", "error", "Distorted", "The baseline annealer seeds its generator. At the original 40 by 30000 budget, independent-seed trials return sizes 13,14,14,14 at length 36 and 14,14,14,14 at length 37. Increasing-set search confirms both optima are 14.", "lab/tsotchke_fit/run_fit.py; lab/tsotchke_fit/seed_control.py; lab/tsotchke_fit/seed_control.json", "full-range seed sensitivity remains unmeasured", "fixed", "computer-assisted")
add("AHEIS3", "gap", "Unknown", "The elementary local computation places the modulus-five group optimum between 42 and 49. The witness passes every directed four-term test. A 50-set violates a double count over the 155 planes, using the certified plane maximum 11 and the odd-modulus coordinate map.", "lab/astra_heisenberg/five.py; lab/astra_heisenberg/five.md", "AHB03 and AHEIS4 give the sharper literature interval. Exact value remains unresolved here.", "open", "computer-assisted")

add("NW6F1", "problem", "Unknown", "The 3/13 plateau ends exactly at cutoff 51: the uniform finite inequality 48 f_52(n) <= 11n+317 certifies a strict drop. The best documented upper here is 11/48, with a 14/65 period-65 lower through cutoff 64.", "lab/astra_prefix_crosscheck/cutoff52-lower.md; neon4-dossier/tsotchke-bridge/results/beta3_D52_strict_drop.txt", "exact value at 52 remains open", "accepted", "computer-assisted")
add("NW6F2", "problem", "Strange", "Four-term bounded-difference densities are exact through 21. The supplied period-56 and period-140 maximizers at D=11 and D=12..13 acquire their first forbidden four-term progression at gaps 12 and 14. D=22 is bounded between 11/27 and 7/16.", "neon4-dossier/tsotchke-bridge/k4_roth_escape_cert.cpp; neon4-dossier/tsotchke-bridge/results/beta4_D11_22_exact_cert.txt", "global priority and all maximizing configurations remain undetermined", "accepted", "computer-assisted")

add("WAVE7", "gap", "Creepy", "The tsotchke-bridge tail run extends the log-concavity check to N=70..92: N=74 is a FAIL_TOP (c_{r-1}^2/(c_{r-2}c_r)=0.976227), all other tested N pass. The historical k=5 receipt reaches D=7 and gives upper 9/14. Its period-two lower seed is invalid at step 2. K5B7 supersedes it with the exact plateau at 7..24. The Wave7 G7 source computes 2-swap components, 5-smooth, digit-reversal and golden-ratio near-AP tables; results are not yet registered.", "neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv; neon4-dossier/tsotchke-bridge/results/beta5_D7_10_and_k4d22.txt; neon4-dossier/tsotchke-bridge/wave7_g7_blindspots.cpp", "tighten k=4 D=22; register the Wave7 tables; N=74 replayed in lab/atlas_review_20261130", "open", "computer-assisted")

add("ADBL1", "gap", "Unknown", "The 3-AP cutoff doubling ratio is exactly 81/104 at D=20..25 and lies in [189/260,99/128] at D=26, strictly below 81/104. All 25 exact ratios and seven enclosures are tabulated.", "lab/beta_decay.py; lab/out/beta_decay.json; seats/astra-cutoff-doubling.md; APFX3", "pointwise slow variation is open", "accepted", "computer-assisted")
add("ADBL2", "gap", "Unknown", "For positive nonincreasing cutoff density, pointwise convergence of the doubling ratio to one along all integers is equivalent to slow variation at every fixed positive dilation, including floor effects.", "seats/astra-cutoff-doubling.md, One dilation suffices; SCALE_COMPARISON.md", "establish or refute the pointwise doubling limit", "accepted", "derived")
add("ADBL3", "concern", "Distorted", "On any H successive doublings for fixed k, a loss by factor q<1 occurs at most log(2k/((k-1)delta(2^(H-1))))/log(1/q) times for 0<q<1. A sparse-jump example shows why frequency control alone leaves pointwise convergence open.", "seats/astra-cutoff-doubling.md, How often can a large loss recur; SCALE_COMPARISON.md; arXiv:0811.3057", "exclude isolated losses using the actual progression constraints", "accepted", "derived")
add("ASPEC1", "blindspot", "Opposite", "For 3-term progression avoidance, the sizes of inclusion-maximal sets form integer intervals at every tested length 1..40. At length 40 there are 364507 maximal sets and all sizes 8..15 occur, including 20 of size 15.", "lab/tsotchke_fit/saturation.md; lab/tsotchke_fit/maximal_spectrum.tsv; two C++ enumerators", "an all-length interval property remains unproved", "accepted", "computer-assisted")

add("K5F7", "bug", "D-flow", "The five-term search accepted period two (word 10) as a seed at cutoff 7 although it contains a progression with step 2. The corrected program validates its lower word and certifies beta_5(D)=16/25 for D=7..24. Separate bit and gap closures cap the finite surplus at 96; the N=19 witness attains it.", "lab/atlas_review_20261130/k5-cutoff7.md; neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp", "retain the invalid seed as a negative control; literature priority of the interval bound is unverified", "fixed", "computer-assisted")

add("MC26", "error", "Illogical",
    "Total probability equals one on the infinite line with unitary phase defects. COMB-042 truncates the shift at walls 60 sites from the origin. The walls are unreachable at t=40. By t=80 the free walk has total probability about 0.99941519. The proposed survival threshold at t=40 distinguishes none of the supports.",
    "lab/comb042_replay/README.md; COMB-042; google-ai-search/INDEX.md block 32 object #23",
    "Specify both the boundary and the observable for long-time transport comparisons.", "fixed", "computer-assisted")
add("MC27", "problem", "Strange",
    "At t=40, the Cantor support uniquely maximizes return to the origin among all 20 maximum progression-free defect sets in [1,40]. Fifteen other maximum supports have a lower position-coin participation number. The original comparison included a duplicate Cantor row and two smaller random sets. Long-time localization and the proposed scattering mechanism remain open.",
    "lab/comb042_replay/README.md; MCB15; original interpretation at revision 4b9cf15",
    "Determine how the rankings change with observation time and with the transport observable.", "open", "computer-assisted")

add("MC28", "problem", "Strange",
    "COMB-043 compares additive and Heisenberg multiplication on the same 64 triples over Z/4. The additive and H_4 maxima are respectively 36 and 32 for four distinct terms, and 64 and 48 for five distinct terms. The additive group has exponent four. In H_4, an increment (u,v,w) has fourth power (0,0,2uv), which has order two exactly when u and v are odd. These 16 order-eight increments yield 1024 ordered five-tuples and 512 distinct supports. The commutator subgroup has order four. Eight disjoint eight-cycles bound the five-term optimum by 48, attained by all sites with first coordinate nonzero.",
    "mega-atlas research/runs/COMB-043_nilpotent_vs_abelian; MCB16; AH5T1; lab/astra_heisenberg/five_term.py; original interpretation in atlas revision 02dd73e",
    "Determine which other even moduli and progression lengths give different maxima for these two coordinate laws.", "open", "computer-assisted")

add("AWALK1", "issue", "Strange",
    "In COMB-042 at step 40 the unique maximum-return Cantor support ranks 13th of 20 by increasing raw spatial second moment and 16th by increasing position-coin participation. Replacing sites 3 and 9 by 2 and 5 uniquely minimizes the second moment.",
    "lab/comb042_replay/extremal_supports.tsv; WalkRankings.lean (Comb042.checkedWalk); verify.py and crosscheck.py in that directory; MC27; MCB15",
    "Keep the time, initial coin and observable with each finite ranking. Worldwide priority: unverified.",
    "accepted", "computer-assisted")
add("ACAP1", "error", "Distorted",
    "Prior-art correction to the scope of the cyclic computation. Corrects: MCB05, MC02, GR121. The two archived MCode outputs have 52 numeric optima across periods 3 through 60. Six entries in that range and the additional attempt at period 177 are null. The 6/19 all-period comparison at cutoff 12 still follows from the cutoff-13 certificate and the period-13 exception.",
    "mcode-lab/results/roth_caps_cache.json; mcode-lab/results/roth_escape.json; lab/atlas_review_20261130/verify_cyclic_coverage.py; OEIS A304884",
    "Attribute any further cyclic value to its own evidence. Preserve all seven missing MCode results.",
    "fixed", "verified")

add("AH5T1", "error", "Strange",
    "Corrects the group-order explanation in MC28. The commutator subgroup of H4 has order four. An element with both horizontal coordinates odd has fourth power (0,0,2) of order two, hence has order eight. Its eight-point orbits give a sharp five-term upper bound of 48, attained by all sites with first coordinate nonzero.",
    "lab/astra_heisenberg/five_term.py; FiveTerm.lean (HeisenbergFive.heisenberg_maximum) and five-term-axioms.txt in that directory; MC28 and MCB16",
    "Use the five-distinct-terms convention and distinguish the fourth power from the commutator subgroup.",
    "fixed", "computer-assisted")

add("AS13EX", "gap", "D-flow",
    "For triple steps 1 and 3 the maximum on [0,n) is ceil(4n/7), with the sole exception f(5)=4. The sharp constant 8 and exact all-length formula are proved in Lean.",
    "lab/sparse_formal/OneThreeDensity.lean; lab/sparse_formal/one_three_density.md; bound AS13F",
    "Determine which other prescribed pairs admit comparable finite formulas.", "fixed", "proof-checked")
add("AQWLC", "issue", "Strange",
    "For the specified walk, agreement of defect maps on [-r,r] implies equal return numerators at step 2r. At t=4 a defect at site 2 changes the numerator from 4 to 20.",
    "lab/comb042_replay/ReturnCone.lean: Comb042.return_locality and boundary_defect_at_four",
    "The finite-support rankings are independently enumerated in AWALK1.", "fixed", "proof-checked")
add("ACDENS", "gap", "D-flow",
    "The cutoff-density specification rejects zero denominators. Uniform upper and lower additive errors imply the density, and any two accepted rational answers agree by cross multiplication.",
    "lab/atlas_review_20261130/CutoffDensity.lean: of_finite_bounds and density_unique",
    "Supply explicit fractions meeting the specifications at (3,52), (4,22) and (5,25).", "accepted", "proof-checked")

add("AIMAX", "gap", "Unknown",
    "In the patched interval model, for every positive progression length and every interval length, the recursive extremal value is attained and bounds the cardinality of every admissible subset.",
    "lean/IntervalMaximum.lean: r_is_interval_maximum, interval_r_attained, interval_length_le_r; lab/out/lean_axioms.log",
    "The asymptotic formula for fixed k at least three remains open.", "accepted", "proof-checked")

add("MC29", "problem", "Strange",
    "COMB-044 proposed equivalence between progression avoidance and cyclic coset cardinality bounds. The forward implication holds; the converse fails even in H_4 for k=4,5. Five consecutive powers of (1,1,0) pass every k=5 occupancy row while containing a forbidden progression. The order-64 objective values agreed with independently established maxima. On order-five cosets the count criterion is sufficient for k=4 and k=5.",
    "COMB-044 local solver and result hashes: lab/astra_heisenberg/coset_relaxation.md; CosetCounterexample.lean; CosetRelaxation.lean; ACOS29; MCB17",
    "Retain the cyclic positions or verify proposed witnesses directly. For m=5 compare against the published geometric bounds.", "refuted", "computer-assisted")

add("ACOS29", "error", "Strange",
    "Corrects MC29 and limits MCB17. The converse of the cyclic coset occupancy bound is false. In H_4 the first k powers of (1,1,0), starting at the identity, satisfy every cyclic coset count and contain a k-term progression, for both k=4 and k=5. Lean also verifies a cyclic counterexample at k=3 on seven sites.",
    "lab/astra_heisenberg/CosetCounterexample.lean: heisenberg_four_counterexample, heisenberg_counterexample, seven_bad_and_good, all_seven_cosets; lab/astra_heisenberg/coset_cuts.py; papers/suite/FRONTIER-ADDENDUM.md, COMB-044",
    "Use the retained cyclic positions to test feasibility. Treat occupancy relaxation maxima as upper bounds and check lower witnesses independently.",
    "refuted", "proof-checked")

add("ACWIN", "gap", "D-flow",
    "The cutoff-density specification implies both finite window and padding bounds for every progression length k>=2. Agreement of bounded and unrestricted predicates on every word of m sites holds exactly when m<=(k-1)(D+1). Equality of the two maxima can persist beyond that threshold.",
    "lean/CutoffWindow.lean: density_sandwich and window_threshold; lean/CutoffWindow.md; SCALE_COMPARISON.md; lab/out/lean_axioms.log",
    "The limit specification is an explicit hypothesis. Its existence and sharp numerical values need additional proofs.",
    "fixed", "proof-checked")

add("ASATPAR", "gap", "Unknown",
    "For an inclusion-maximal k-AP-free subset of an N-site interval with s selected sites and k at least four, every site is 2u-v for selected u,v. Thus N is at most s squared. For odd s, N is at most s(s-1)+1. The endpoint representation can fail at k=3.",
    "lean/SaturationEndpoints.lean: odd_size_bound, minimum_six, three_term_boundary; lab/saturation_endpoints/README.md; Csajbok and Nagy arXiv:2401.06283; AS20",
    "Determine the asymptotic order of the minimum at k=4. Priority: unverified.", "accepted", "proof-checked")
add("ACERTGAP", "gap", "D-flow",
    "The certificate envelope in P1 Theorem 5.4 is strictly above the three-term interval maximum at every length from 45 onwards. The finite scan covers lengths below 211. Interval subadditivity and the minimum certified slope extend strictness to all larger lengths.",
    "lean/CertificateGap.lean: r_subadditive and row_gap; lab/tests/test_certificate_gap.py; papers/suite/p1/src/05_thm.md",
    "The arithmetic theorem assumes the imported extremal value and certified slope inputs. Keep the finite replay with the proof.", "fixed", "proof-checked")
add("AGRAPHINT", "bug", "D-flow",
    "Signed overflow in the MCode edge inequalities could accept zero as an upper density on the step-one triple graph. An arithmetic range test and an exact fallback reject the invalid potential.",
    "lab/mcode_graph_replay.md; mcode-lab/probe/test_mcode_alpha.py",
    "Replay the arithmetic controls and compare all archived solver outputs.", "fixed", "verified")
add("AGRAPHPER", "bug", "D-flow",
    "The periodic-word checker could miss progressions crossing multiple periods, including difference ten in the repeated word 10. The repaired predicate tests modular indices directly.",
    "lab/mcode_graph_replay.md; mcode-lab/probe/test_mcode_alpha.py",
    "Retain the short-period control in the independent cross-check.", "fixed", "verified")
add("ARZTAB", "error", "Distorted",
    "Prior-art correction to the printed Raff-Zeilberger table: the last listed cutoffs are 17, 8 and 5 for progression lengths 3, 4 and 5 respectively. The online list of periodic constructions is a separate source. Corrects: D01.",
    "Raff and Zeilberger arXiv:0907.2831, Exact Values table; https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html; ASB09",
    "Consult the table and the online constructions separately when comparing priority.", "fixed", "verified")
add("AC422V", "gap", "D-flow",
    "At k=4 and D=22 the larger-table replay of Neon's unchanged transition checker completed the outstanding check of 23/55: 94,724,059 histories, 95,095,130 edges and maximum surplus 318. Together with the period-27 witness this leaves the interval [11/27,23/55]. The earlier capacity stop in GR210 is retained as historical evidence.",
    "lab/cutoff22-23-55/README.md; grok-dossier/lab/prefix_cert/runs_k4_D22.txt; grok-dossier/lab/prefix_cert/RESULTS.md; AC422B; GR210",
    "Close the remaining interval of width 16/1485. Worldwide priority: unverified.", "fixed", "computer-assisted")
add("AC422L", "gap", "D-flow",
    "For any rational density satisfying the four-term cutoff-22 limit specification, the all-word upper inequality with coefficients 55, 23 and offset 318 implies the bracket [11/27,23/55]. The period-27 lower construction is verified for every prefix. The bracket width is 16/1485.",
    "lean/CertificateGap.lean: four22_density_bracket, four22_period_admissible, four22_bracket_arithmetic; lab/cutoff22-23-55/README.md; AC422V",
    "Encode or independently check the external graph-certificate hypothesis in Lean.", "accepted", "proof-checked")
add("ANOTATION", "conflict", "Meta",
    "The prose guide now points to the single paper symbol table. It distinguishes rounding a descriptive approximation to nearest from rounding the endpoints of a rigorous interval outward. Register handoffs use the next-action field. Corrects: GR209.",
    "docs/NOTATION.md; papers/suite/common/notation.md; papers/suite/tools/check_numbers.py; lab/tests/test_registry_schema.py",
    "Check interval containment in the printed tables on each rebuild.", "fixed", "verified")

add("ACROSS22", "gap", "D-flow",
    "At four-term cutoff 22 the two certified affine upper bounds cross at length 34. The bound with slope 13/31 gives a strictly smaller integer cap at every length from 78 onwards. Both integer caps are 38 at length 77.",
    "lean/CertificateGap.lean: cutoff22_affine_crossover and cutoff22_strict_tail; NW6B2; GR205; papers/suite/FRONTIER-ADDENDUM.md",
    "The comparison concerns two upper certificates. The exact cutoff density is open.", "fixed", "proof-checked")

add("AC422SH", "gap", "D-flow",
    "A 20-site witness in [1,34] attains the additive constants 82, 178, 248 and 318 for the four recorded cutoff-22 certificate slopes. At slope 23/55 no smaller all-length constant works. The 23/55 integer bound first improves on 18/43 at 77 and strictly improves it at every length from 2345.",
    "lean/CertificateGap.lean: cutoff22_witness34, cutoff22_four_sharp_intercepts and cutoff22_23_55_strict_tail; lab/cutoff22-23-55/README.md; grok-dossier/lab/g2_k4.jsonl; AC422V",
    "The upper certificates remain computational premises. The exact limiting density is open.", "fixed", "proof-checked")

add("AC59Q", "gap", "Meta",
    "For every N >= 1 the smallest adjacent ratio r_j(N)/r_{j+1}(N) over 3 <= j <= 64 is at most the 62nd root of r_3(N)/r_65(N). This pointwise inequality requires no asymptotic input. A fixed index with liminf zero follows under Proposition 5.8.",
    "grok-dossier/lean-ci/proofs/GrokCor59.lean: cor5_9_pointwise and cor5_9_of_prop5_8; papers/suite/p1/src/05_thm.md, Corollary 5.9",
    "The pointwise minimizing index can depend on N. Proposition 5.8 remains a hypothesis in the fixed-index Lean declaration.", "fixed", "proof-checked")
add("ATEXCLIP", "bug", "Meta",
    "The standalone four-page Neon TeX rendering clipped the formula in Theorem 6.1 and the heading and list marker in Theorem 7.1. Moving the formula to display math and the filenames into prose puts all extracted text lines within the page boundaries.",
    "docs/research/LANGUAGE_CHECKS.md: LANG02 follow-up; neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.tex",
    "Check the four-page TeX rendering separately from the 19-page Markdown edition when changing typography.", "fixed", "verified")

add("AREGSTAT", "error", "Meta",
    "The open-issues summary previously added unknown findings to its Open column. It now displays unknown separately and reports all five raw register statuses.",
    "grok-dossier/tools/make_open_issues.py; grok-dossier/OPEN_ISSUES_REGISTER.md; .github/workflows/grok-novelty-gate.yml",
    "Compare the generated status table with FINDINGS.tsv on every change.", "fixed", "verified")
add("ACIA25", "bug", "Meta",
    "At 423c16e78711 the repaired original checklist recognizes pinned runner names and passes all 69 applicable items. The vendored checker passes all 70. The B02 dependency-layout applicability decision accounts for the different denominators.",
    "repo-checklist/A25_REPLAY.json; repo-checklist/README.md; scripts/test_repo_checklist.py",
    "Use rule and scanner hashes when comparing audit editions.", "fixed", "verified")
add("AGAPMEM", "gap", "D-flow",
    "For four-term progressions and every positive cutoff D, the final 3D sites determine legality of the next occupied site. For every D there is a pair of admissible words with identical suffixes of length 3D-1 and different extension decisions.",
    "lean/GapHistory.lean: admissible_appendGap and one_less_age_insufficient; lab/cutoff22-23-55/gap-history.md",
    "Sharpness concerns contiguous suffix length. Other representations may compress the states.", "accepted", "proof-checked")
add("APREFINT", "bug", "D-flow",
    "The prefix dump reader accepted a false affine bound at k=3,D=1 after signed arithmetic overflow. The repaired reader rejects the explicit nine-site counterexample and verifies the retained four-term cutoff-22 dump.",
    "lab/tests/test_prefix_dump.py; grok-dossier/lab/prefix_cert/README.md; papers/suite/FRONTIER-ADDENDUM.md",
    "Keep the archived reader identity with its original run and replay large parameter controls.", "fixed", "verified")
add("APROGTR", "error", "D-flow",
    "The program description overstated what slow variation would give. Under that hypothesis the comparison identifies interval density with the cutoff density up to relative error tending to zero. An explicit equivalent for either one still requires a separate estimate.",
    "PROGRAMS.md: P1 and P2; SCALE_COMPARISON.md: converse transfer",
    "The pointwise slow-variation hypothesis and the explicit equivalent both remain open.", "fixed", "derived")
add("ANPAPER", "error", "Meta",
    "Corrected the Neon paper's PSD threshold, the scope of its Nat.log2 counterexample and the finite game sequence against their mathematical evidence. The standalone and Markdown renderings are separately identified.",
    "docs/research/LANGUAGE_CHECKS.md; neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.md; neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.tex",
    "Use the exact lift certificate for the threshold and the stated finite move rule for the game.", "fixed", "verified")

add("ALADREP", "bug", "D-flow",
    "Two ladder commands printed a complete-replay message even when upper bounds were skipped or required the separate C checker. They now reject malformed binary witnesses and report the number of lower, Python upper, skipped and C-only checks.",
    "grok-dossier/beta_ladder/README.md; grok-dossier/beta_ladder/verify.py; grok-dossier/beta_ladder/verify_k.py; lab/tests/test_grok_ladder_replay.py",
    "Inspect both full Python summaries and the two separate C upper replays.", "fixed", "verified")

add("AST422X", "gap", "D-flow",
    "The four-term cutoff-22 density equals 16/39. The period-78 word has 32 ones. A checkpoint certificate proves 39 f(n) <= 16n+236 on every interval; 20 sites at length 34 realize 236. This closes the interval in AC422V.",
    "lab/cutoff22-future/README.md; lab/cutoff22-lower/README.md; lab/cutoff22-future/replay.py; arXiv:0907.2831",
    "Determine the density at cutoff 23. Worldwide priority: unverified.", "fixed", "computer-assisted")
add("AST422K", "gap", "Meta",
    "Lean proves the arbitrary-word upper bound from the root and repeating-block conditions, verifies every prefix of the period-78 construction, and deduces the limit specification and the optimal intercept. The complete finite certificate was independently checked in C++ and native Lean with 811,806,470 visits, outside kernel reduction.",
    "lab/cutoff22-future/LEAN-REPLAY.md; lab/cutoff22-future/BlockInduction.lean: cutoff22_affine_of_blocks; lab/cutoff22-lower/Period78.lean: prefix_lower, exact_of_upper, intercept_necessary; lab/cutoff22-future/README.md",
    "Connect a fully kernel-evaluated finite certificate to the block closure hypotheses.", "accepted", "proof-checked")
add("AST422R", "gap", "Meta",
    "The native Lean 4.35 reader checked all 94,724,059 histories and 95,095,130 edges of the archived 23/55 certificate, reproducing maximum 318.",
    "lab/cutoff22-23-55/lean-replay.json; lab/cutoff22-23-55/Cutoff22Replay.lean; lean/Cutoff22Induction.lean",
    "A kernel evaluation of the complete external blob, or a refinement proof for the binary reader, remains open.", "fixed", "computer-assisted")
add("ASTRATIO", "problem", "N-flow",
    "The published Kelley-Meka and O'Bryant estimates imply that one fixed j between 3 and 4096 has r_j(N)/r_{j+1}(N) <= exp(-d (log N)^(1/12)) on a set of upper asymptotic density at least 1/4094, for some d>0.",
    "lab/fixed_index_density/README.md; grok-dossier/lean-ci/proofs/GrokFixedIndex.lean; arXiv:2302.05537; O'Bryant 2011",
    "The fixed-index full limit and identification of the index remain open. Worldwide priority: unverified.", "accepted", "derived")

add("ASTPAPER", "bug", "Meta",
    "A literal vertical bar in a research table silently discarded three CPU, WebAssembly and greedy comparisons during paper generation. Inline mathematics now survives the table parser and the release verifier checks the rendered rows.",
    "docs/research/ECOSYSTEM.md; scripts/test_academic_pack.py; lab/astra_moonlab/circuit/; scripts/verify_academic_pack.py",
    "Replay the rendered-table regressions when changing the parser.", "fixed", "verified")
add("ASTPIN", "gap", "Meta",
    "The main academic pack now identifies its research source by full Git commit and checks source bytes against that reachable object. Corrects: GR211.",
    "scripts/paper_snapshot.py; scripts/build_white_paper.py; scripts/test_academic_pack.py; white-paper/README.md",
    "Verify each edition against its pinned source and run strict-current checks for the live release.", "fixed", "verified")

add("ACK22SIZE", "issue", "Meta",
    "The first AP4BLOCK archive for the exact four-term cutoff-22 bound exceeded the checklist's five-MiB threshold. Sorting the complete checkpoint rows by their numeric keys before ordinary XZ compression puts the certificate below the threshold.",
    "lab/cutoff22-future/README.md; lab/cutoff22-future/replay.py; repo-checklist/AUDIT.md; original archive at 10c1702",
    "Run replay.py --regenerate for the canonical raw and XZ bytes. Pass --compare-original OLD_XZ to check every historical key and label.", "fixed", "verified")

add("AST423P", "gap", "D-flow",
    "Four-term cutoff densities equal 11/27 throughout 23 through 26. The length-n finite maximum lies between ceil(11n/27) and floor((11n+166)/27). At lengths starting at 82 the exhibited word fails cutoff 27.",
    "lab/cutoff23-26/certificates.json; lab/cutoff23-26/verify.py; lean/Cutoff23Plateau.lean: exact_of_upper, intercept_sharp, cutoff27_prefix_iff; arXiv:0907.2831",
    "Determine beta_4(27). Worldwide priority: unverified.", "fixed", "computer-assisted")
add("AST422C", "gap", "Meta",
    "At cutoff 22 the 44 recent-site bits and 22 forbidden-endpoint bits determine all positive-prefix continuations and their final surplus. The compressed block hypotheses imply the all-word bound.",
    "lab/cutoff22-future/Compression.lean: step_compress, reader_step, identical_continuations, affine_of_compressed_blocks",
    "Connect executable binary parsing, machine bit operations and the complete file traversal to the semantic checker.", "accepted", "proof-checked")
add("ASTROTH", "gap", "Meta",
    "For every natural interval length including zero, the formal-conjectures three-term maximum on [1,N] equals Mathlib's rothNumberNat N. Translation of intervals eliminates the one-site slack in the earlier comparison. Corrects: GR129.",
    "docs/research/HistoricalFindings.lean: maxCard_three_eq_rothNumberNat; docs/research/HISTORICAL_REPLAY.md",
    "The transferred theorem applies to the same finite maximum at each length.", "fixed", "proof-checked")

add('GR215', 'issue', 'Meta',
    'Live Pages dossier updated in place under Alex t22s3. Added the director credit “Directed by Alexander S. Donahue (0thernes)” and a generated current-status preamble (β_4(22)=16/39, β_4=11/27 for 23–26, β_3 through 51 and [14/65, 11/48] at 52, cake_lpr 312/312, Lean coverage, findings counts, r_3(212) unchecked) from BOUND_ZOO.csv, coverage.tsv, FINDINGS.tsv and the certificates inventory at build time. The 30 November 2026 narrative is kept; superseded figures get dated inline updates, not silent deletion. Companion pages: papers (PDFs), Lean coverage, certificates inventory, claims atlas. DeepSeek is listed per the project director, with no in-repo research artefacts invented. Antigravity is noted as the platform for the Opus seat. Closes GR214.',
    'site/build_site.py; site/live_status.py; site/index.html and companion HTML; reports/Erdős 142 Opus research dossier.md (author line, §3.7, r_3(212), §20 addendum); site/README.md; .github/workflows/pages.yml; grok-dossier/pages/contributors.json (evidence list, not deployed)',
    'Confirm the Pages workflow deploys and https://0thernes.github.io/erdos-142-atlas/ returns 200 with the director credit and 16/39.', 'fixed', 'verified')
add('GR216', 'bug', 'Meta',
    'grok-lean-core failed on e748e7a and 247eb68: after the GrokFinite shards compiled, run.sh invoked lean on an absolute path to GrokWitness.lean from inside the shard directory, and Lean 4.35.0 rejected the file as not contained in that root. The GrokFinite checks themselves passed.',
    'grok-dossier/lean-core/run.sh; CI logs for 46716589076 and 46718322330',
    'Copy GrokWitness.lean into the shard directory and compile the relative path. Re-run grok-lean-core.', 'fixed', 'verified')
add('GR217', 'issue', 'Meta',
    'The Neon white paper still states that four-term cutoff 22 is the bracket [11/27, 23/55] and that both exact cutoff densities remain open. That is stale: the atlas established β_4(22)=16/39 (computer-assisted) and β_3(52) remains the open bracket [14/65, 11/48]. neon4-dossier/CLAIMS.md already has a dated 1 December 2026 C38 update for 16/39, but neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.md (and the HTML render, paragraph “Exact cutoff densities”) was not updated. The same current-bound wording 11/27 ≤ β_4(22) ≤ 7/16 also remains in neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md and seats/neon-report.md. 23/55 and 7/16 stay valid weaker certificates.',
    'neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.md; neon4-dossier/paper/NEON4_ERDOS142_WHITE_PAPER.html; neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md; seats/neon-report.md; compare neon4-dossier/CLAIMS.md (dated C38 update) and papers/suite/FRONTIER-ADDENDUM.md',
    'Fix the Neon white paper and the leftover current-bound wording in the Tsotchke bridge note and seats/neon-report so they record β_4(22)=16/39 as computer-assisted, keep 23/55 and 7/16 as valid weaker certificates, and match the dated C38 update already in CLAIMS.md.', 'open', 'verified')

add('GR218', 'gap', 'Bounds',
    'LC03 (docs/research/AUDIT_20261201_laneC.tsv) recorded that BOUND_ZOO had no row for Elsholtz-Roth arXiv:2611.40206v1 or for Strjker C=2.219927. Elsholtz-Roth is already in the zoo as ERB01-ERB04 (reported). This row adds Strjker. The Zenodo software record doi:10.5281/zenodo.24664164 (v1.0.0, published 29 Nov 2026; title and DOI confirmed on 1 Dec 2026; the GitHub repo dhrstrijker/erdos-142-d4-block returns HTTP 200) states an 18-cell 4-D block of exact volume mu=44111015246018168349116613089/518400000000000000000000000000. Independent 30-digit arithmetic gives sqrt(2 ln(1/mu))=2.21992685... printed 2.219927 and the base-2 form sqrt(2 log_2(1/mu))=2.66640388... printed 2.666404, and mu>49/576. The construction, overlap certificates and Lean claims were not re-derived here. The constant sits between 555tery 2.219010 (B050, better) and EHPS 2.220039 (B008, worse), and is superseded as best by ERB01. Label reported. Corrects: LC03.',
    'doi:10.5281/zenodo.24664164; github.com/dhrstrijker/erdos-142-d4-block; reports/Erdős 142 Opus research dossier.md §4.4; BOUND_ZOO STR01-STR02; papers/suite/tools/check_constants.py',
    'none for the zoo row; an independent Lean replay of the construction remains open',
    'fixed', 'reported')


# LEAN: five rows shipped with the placeholder disposition 'none'.  Give each a real
# lean will - the smallest concrete move that closes, sharpens or retires the row -
# without rewriting the rows themselves (their text is another seat's work).
_LEAN_WILL = {
    "GR122": "close on the next register sweep: confirm B047 and neon C18 still carry the credits, then retire the row",
    "GR176": "leave as the validation record: the Moonlab annealer beat no classical bound here, so no further annealer runs are warranted",
    "GR177": "leave as the validation record: Eshkol QAOA matched the numpy reference and found no advantage, so extend only if a classical bound is at stake",
    "GR186": "re-read grok-dossier/README.md at every release and keep the push-status sentence current",
    "GR191": "keep the four-implementation cross-check as the standing witness for rows 58 to 65, and extend it to the next failing rows when they are found",
}
F[:] = [(r[0], r[1], r[2], r[3], r[4], _LEAN_WILL.get(r[0], r[5]), r[6], r[7]) for r in F]

add('MC30', 'issue', 'Meta', "The original A24 scan identified a research comparison label in the Grok lane's in-progress D2GS_map.csv. Its spelling matched the scanner's generic sk prefix rule. The next round found that reproducing the label itself in this register also triggered A24 in generated copies. The linked historical row preserves the exact spelling. MC23 records the separate earlier image-data false positive.", 'Original MC30 row and scan scope (1,865 tracked and untracked paths): https://github.com/0thernes/erdos-142-atlas/blob/9e891757618ebbf5232ceabf611d52ecddccb169/FINDINGS.tsv#L558; scripts/Audit-Repo.ps1 hygiene rule; MC23', 'Replay both checklist implementations on a clean release, and inspect any separately submitted research map when it enters the tracked tree.', 'open', 'verified')

add("ASTDIMACS", "gap", "Meta",
    "For every interval length and threshold, SatPrefixCounter.exists_extension_iff characterizes existence of a counter extension for a fixed vector of selected sites in the logical model of the finite SAT encoding. The interval count is clipped at the threshold; for an exactly threshold-sized support clipping is immaterial. The Python emitter has a finite differential test.",
    "lean/SatPrefixCounter.lean; lean/VerifyFiniteAxioms.lean; lab/tests/test_r3_prefix_dimacs.py; grok-dossier/lab/r3_212/README.md",
    "Prove that a general DIMACS serializer emits precisely these clauses. The target-44 decision for 212 is open.", "accepted", "proof-checked")
add("ASTROUND", "gap", "Meta",
    "For a positive scale t and nearest-integer offset d of magnitude at most one half, the loss in the symmetric Behrend objective is a*d^2/(t+d) when t+d is nonzero. The Lean file also establishes a uniform small-error estimate for sufficiently large t. It formalizes the rounding step of P5.15.",
    "grok-dossier/lean-ci/proofs/BehrendRounding.lean: rounding_loss, nearest_loss_le, nearest_loss_small; papers/suite/p1/src/05_thm.md",
    "Formalize the logarithmic substitution that connects the rounding lemma to the complete asymptotic argument.", "accepted", "proof-checked")

add("ASTLEDGER", "bug", "Meta",
    "The 0.6.0 task ledger used bound shapes as instructions and counted evidence labels as open findings. The regenerated ledger counts the literal open status in FINDINGS.tsv and gives bounds a replay or verification task.",
    "scripts/lean_wills.py; lab/tests/test_lean_wills.py; GitHub Actions run 46738241114",
    "Regenerate the ledger and compare its finding IDs and open count with the canonical TSV.", "fixed", "verified")
add("ASTBLOB", "issue", "Meta",
    "The pinned inventory used to retain every Git blob in memory. Streaming distinct objects now preserves all four reports byte for byte on c124b52. An independent Git tar export matched the path, byte length and SHA-256 for every one of the 1687 files.",
    "scripts/audit_inventory.py; scripts/test_source_inventory.py; docs/research/INVENTORY_REPLAY.md",
    "Repeat the archive comparison when changing Git input handling.", "fixed", "computer-assisted")
add(
    "CDXBLOCK", "gap", "D-flow",
    "The compressed-history block induction now handles arbitrary cutoffs. At cutoff 23 the initial and repeating checkpoint obligations imply the density 11/27 for every cutoff from 23 through 26. For each positive cutoff D the last pending-endpoint bit can affect legal extensions.",
    "lean/Cutoff23Plateau.lean: exact_of_checkpoints; lab/cutoff22-future/Compression.lean: last_pending_bit_necessary; lab/cutoff23-26/README.md",
    "Kernel evaluation of the numerical checkpoint closure remains open.", "fixed", "proof-checked",
)
add(
    "CDXSATERR", "error", "Opposite",
    "The assertion that an occupied pair has at most k−1 completions fails at k=3. The pair {3,5} in [7] has completions 1, 4 and 7. Two incidence bounds replace this argument for inclusion-maximal sets.",
    "ATLAS.md §8.1; CDXSAT1B and CDXSAT2B in BOUND_ZOO.csv; papers/suite/tools/check_dec01_errata.py",
    "Retain the counterexample with the corrected proof in future editions.", "refuted", "verified",
)
add(
    "CDXSAERR", "error", "Meta",
    "The asserted uniform remainder excess of at most one in the 19-site Sherali–Adams argument fails. The feasible integral support {0,1,3,4} at length five has excess 3/2. The all-length strict bound uses the replacement block argument.",
    "neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md; docs/research/SCIENTIFIC_REVIEW.md; papers/suite/tools/check_dec01_errata.py",
    "Keep the five-site control beside the replacement proof.", "fixed", "verified",
)
add(
    "CDXMODEL", "bug", "Meta",
    "At target zero the SAT encoder omitted its stated reflection constraint. The repaired encoder passes exhaustive small-model checks. Complete assignments for 43 sites pass all clauses of the production formulas at N=211 and N=212.",
    "grok-dossier/lab/r3_212/model-replay.json; grok-dossier/lab/r3_212/check_model.py; lab/tests/test_r3_frontier_model.py",
    "A 44-site model or a checked impossibility certificate is still required to settle r_3(212).", "fixed", "computer-assisted",
)

add('MC31', 'issue', 'Meta', 'The A24 false positive is still open on a working tree, and the byte-level scan now finds two matching slugs rather than one. Both live in the same untracked, in-flight map file of another lane, research_notes/Erdos 142 Opus research dossier/reconciled/D2GS_map.csv: one slug names a bitmask-code comparison and one names a 2020 log-barrier claim. Neither is a credential and no secret is involved. The row must not reproduce either slug, because reproducing a secret-shaped literal in this register is what propagated it into generated copies; the historical row keeps the exact spelling behind a permalink. The vendored scanner is deliberately left unweakened.', 'scripts/Audit-Repo.ps1 hygiene rule; a byte-level scan of all 1869 tracked and untracked paths of this checkout finds exactly two matches, both in that one untracked file; MC30 for the original instance and the linked historical row; MC23 for the separate earlier image-data false positive', 'the owning lane re-spells both slugs when it commits the map, or the upstream standard grows a data-slug exemption; until then A24 reports this one false positive and no other item fails', 'open', 'verified')
add('MC32', 'bug', 'Meta', 'The register generator could not run. At 57bf37e scripts/gen_tables.py called add() with a single list argument instead of the eight positional arguments its signature takes, so the module raised TypeError before writing any table and the command aborted. The four generated registers therefore could not be regenerated at all, and the CI step that diffs them against the committed copies never produced a fixed point. The malformed call is replaced by the documented signature, and the corrected MC30 row is registered with the exact spelling behind a permalink.', 'python scripts/gen_tables.py at 57bf37e raises TypeError: add() missing 5 required positional arguments; the call sat immediately after the F slice reassignment in scripts/gen_tables.py; the CI step Register fixed point in .github/workflows/ci.yml depends on this command succeeding', 'keep the call signature add(i, cls, zone, finding, evidence, nxt, status, label) and run python scripts/gen_tables.py before every commit that touches the registers', 'fixed', 'verified')
add('MC33', 'conflict', 'Meta', 'Identifier collisions across the registers, found while extending the disposition ledger to every open register. The owner-action register grok-dossier/alex_only.tsv uses AX01, AX02, AX03, AX04, AX06, AX07, AX08 and AX09 for release-administration actions, while FINDINGS.tsv uses the same prefix for research observations, among them the N=58,59 log-concavity counterexample under AX01. The Lean coverage table uses E07, E10, E12, E13, E14, E19, E21, E24 and E29 for proof status, while grok-dossier/errata_status.tsv uses the E prefix for errata, and the round-6 checklist line D10 shares its prefix with a findings row. Any tool or reader that resolves an identifier across registers can confuse two different items, which is the class GR21, GR202 and OI16 already record for the C prefix.', 'the identifiers of FINDINGS.tsv intersected with those of grok-dossier/alex_only.tsv, grok-dossier/errata_status.tsv, grok-dossier/lean-coverage/coverage.tsv and grok-dossier/ROUND6_PROGRESS.md give eighteen colliding identifiers; FINDINGS AX01 is the entropy-tail counterexample and alex_only AX01 is the Zenodo deposit; FINDINGS GR202 and GR21 record the same class for the C prefix', 'prefix the owner-action, coverage, errata and checklist identifiers with their register, for example AX-O01, C-E07 and R6-D10, or record the scoping rule in AGENTS.md; until then the disposition ledger keys its rows on the pair of kind and identifier and lists the collisions in its own section', 'open', 'verified')

add("ASTERR27", "bug", "Meta",
    "The historical December errata replay counted occurrences of the correct value of 27^11 as repairs, and its finding-specific field update treated the next-action column as status. The correct decimal is 5,559,060,566,555,523. These were replay and bookkeeping defects.",
    "scripts/apply_errata_2026-12-01.py; seats/grok-corrections-for-google-ai-lane.md; Git history before e01a644",
    "Replay the errata on a temporary copy and verify that a second run produces no edits.", "fixed", "verified")
add("ASTSATROW", "bug", "Meta",
    "The finite LRAT replay driver formerly resumed a saved verdict by its case key without requiring the current input and proof hashes and tool identity. A change to a case or checking binary could therefore reuse stale work. The archived proof receipts can be checked against the four original ledgers.",
    "grok-dossier/lab/verified_sat/lrat_replay.py; grok-dossier/lab/verified_sat/test_lrat_replay.py",
    "Replay the malformed and mismatched receipt controls whenever the resume format changes.", "fixed", "verified")
add("ASTINTERVAL", "gap", "N-flow",
    "For the atlas interval maximum, Lean checks monotonicity in length and in progression length under the stated positivity hypotheses, the exact value when the interval is shorter than the progression, and the one-site and finite-extension upper bounds.",
    "lean/IntervalLaws.lean: interval_r_mono, interval_r_mono_terms, interval_r_short, interval_r_step_le, interval_r_extension_le",
    "Use the interval laws when transporting a finite estimate between lengths or progression sizes.", "fixed", "proof-checked")

add("AST427W", "gap", "D-flow",
    "One 14-site support modulo 35 avoids every four-term progression of step 1 through 34. Every prefix of the deposited rotation contains at least two fifths of its length in occupied sites. The sharp prefix-length boundary at step 35 is 105. The width between this lower density and the inherited upper bound 11/27 is 1/135.",
    "lean/Cutoff27Period35.lean; lab/cutoff27-period35/README.md; arXiv:0907.2831; priority: unverified",
    "Determine the unrestricted density at cutoff 27 or improve either endpoint.", "accepted", "proof-checked")
add("CDX54", "gap", "D-flow",
    "Period 54 can contain at most 21 sites at four-term cutoff 27. Each of three residue classes has at most seven sites. The Lean proof discharges the finite counting step. Separate SAT and exhaustive subset checks certify that seven is sharp in the 18-site subproblem.",
    "lean/Cutoff27Period54.lean: cap18, witness18_attains, period54_cap; lab/cutoff27-period54/receipt.json; AST427P; priority: unverified",
    "The native search and an independent coset enumeration give the exact period-54 maximum of 18 (CDX54EX). The unrestricted density at cutoff 27 remains open.", "accepted", "proof-checked")
add("AST427P", "problem", "D-flow",
    "At each four-term cutoff 27 through 34, the optimum among periods at most 81 equals 2/5. Periods up to 27 cannot have a single occupied residue. The 54 exhaustive cutoff-27 searches at larger periods visited 538,649,154 nodes. Any periodic construction attaining 11/27 at cutoff 27 must have period at least 108.",
    "lab/cutoff27-period35/periods28-81.tsv; lab/cutoff27-period35/verify.py; lab/cutoff22-lower/period_search.cpp; arXiv:0907.2831; priority: unverified",
    "Search larger periods for a better lower bound or supply an all-period upper certificate.", "accepted", "computer-assisted")

add("ASTFIG01", "bug", "D-flow",
    "The public three-term density diagram stopped at cutoff 18 while its caption described cutoff 19. The chart and accessible exact-value table now cover all 51 certified integer cutoffs.",
    "site/pages_extra.py; site/test_pages.py; grok-dossier/beta_ladder/ladder.json; lab/astra_prefix_crosscheck/cutoff39.tsv; ASB14",
    "Replay the diagram regression when a cutoff certificate changes.", "fixed", "verified")
add("ASTFIG02", "error", "Everything",
    "The order-64 group diagram placed five-term densities in a status column. Under the distinct-site convention the abelian maxima are 36 and 64, and the Heisenberg maxima are 32 and 48, for lengths four and five respectively. Each displayed entry now cites the applicable result.",
    "site/test_pages.py; lab/astra_heisenberg/README.md; lab/astra_heisenberg/FiveTerm.lean; lab/astra_heisenberg/five_term.py",
    "Check the group operation, distinct-site convention and row and column labels whenever the comparison changes.", "fixed", "verified")

add("ASTP1CITE", "bug", "Meta",
    "The P1 proof filter dropped bibliography formatting for citations inside Theorem 5.5 and Proposition 5.8. The filter now passes the original citation nodes to the LaTeX writer.",
    "papers/suite/common/amsthm.lua; lab/tests/test_paper_build.py test_proof_preserves_natbib_citations_and_a_single_qed; 4334e5b",
    "Run the paper build regression after changing the proof filter.", "fixed", "verified")
add("AST365", "gap", "Everything",
    "A second implementation checked the 365-site ternary deletion census. Every 65-site progression-free set on this interval would omit at least five of the 64 seed sites. The unrestricted SAT retry returned INDETERMINATE.",
    "lab/szekeres365-neighborhood/README.md; crosscheck.py; results.json; minisat365.txt; d00127a",
    "Find a 65-site witness on the full interval or certify its exclusion.", "open", "computer-assisted")

add("CDXS4R", "gap", "Opposite",
    "The exact minimum size of an inclusion-maximal four-term-free set on intervals of lengths 45 to 54 is respectively 13, 14, 14, 15, 15, 16, 16, 16, 16, 16. The ten native witnesses pass an independent direct maximality test.",
    "lab/saturation4_certificates/intervals.json; neon4-dossier/rust/wave3_sat4_games.rs; lab/saturation4_certificates/README.md; AS20; priority: unverified",
    "Separate exhaustive search from proof-trace coverage at each length.", "accepted", "computer-assisted")
add("CDXS4U", "gap", "Opposite",
    "The minimum maximal four-term-free set is unique at interval lengths 25 and 33, with sizes nine and eleven. At length 27 the two minimizers are reflections. Projected SAT gives all labelled minimizer counts for lengths 25 to 35.",
    "lab/saturation4_certificates/counts.json; lab/saturation4_certificates/receipts.json; lab/saturation4_certificates/replay.py; AS20; priority: unverified",
    "Use the five archived proof traces for the stated lower bounds and uniqueness cases.", "accepted", "computer-assisted")
add("CDXS4E", "gap", "Opposite",
    "A maximal progression-free set on an interval extends to any longer interval by adding at most one point per extra site. Hence the minimum maximal size can rise by at most m on extension by m sites.",
    "lean/SaturationEndpoints.lean: maximal_one_site_extension, maximal_finite_extension; lab/saturation4_certificates/README.md",
    "Apply the witness extension in comparisons between interval lengths.", "fixed", "proof-checked")

add("AST365D7", "gap", "Everything",
    "Every 65-site set in [365] avoiding three-term progressions would omit at least eight of the 64 ternary seed sites. Two independent searches agreed on all 704,494,193 deletion sets of size at most seven and all 4,893,284 candidate supports.",
    "lab/szekeres365-neighborhood/README.md; deletions.cpp; outsider_census.cpp; outsider_census.tsv; AST365; OEIS A065825",
    "Find a 65-site witness with at most 56 seed sites or certify the unrestricted upper bound.", "open", "computer-assisted")

add("CDXPL19", "gap", "D-flow",
    "For three-term cutoffs 19 through 26, every interval length 27q+14 has finite maximum 8(q+1). The period-27 lower construction was published by Halbeisen and Halbeisen in 2005. The cutoff-19 interval certificate gives the matching upper bound and sharp additive constant 104.",
    "Halbeisen and Halbeisen (2005), p. 119; lab/neon_plateau_replay/README.md; lean/Cutoff19Plateau.lean; B052",
    "Formalize the cutoff-19 interval certificate to discharge the remaining Lean hypothesis. Historical priority remains unverified.", "fixed", "computer-assisted")

add('MC34', 'gap', 'Meta', 'The disposition ledger did not reach five registers that record open items, so 149 unsettled questions had no owner: the 53-row conflict register (32 still open), the 46-row Lean missing inventory (23 not settled), the 58-row decisions register (16 handed off or owner-only), and the 88 rows other lanes have proposed but not merged. A conflict is one of the ten classes, so a conflict without a disposition was a question nobody owned. The ledger now reads all five and assigns each row a move taken from its own source text.', 'seats/CONFLICTS.tsv; grok-dossier/lean-coverage/missing_inventory.tsv; grok-dossier/resolutions.tsv; grok-dossier/CONFLICTS_PROPOSED.tsv; grok-dossier/FINDINGS_PROPOSED.tsv; LEAN_WILLS.md', 'keep the ledger reading every register that records an open item, and add each new register to the ledger test so a dropped register fails the suite', 'fixed', 'verified')
add('MC35', 'problem', 'Meta', 'The formally verified SAT evidence existed in three independent archives, and only two were in the ledger and the certificates page. The third, the 1 December replay archive with 312 portable receipts, was not counted anywhere. Its 312 rows were compared against the original CakeML receipts: every k and N key matches, all 312 LRAT digests are identical, and every verdict is s VERIFIED UNSAT. The finite upper bounds are therefore confirmed by a third independent run.', 'grok-dossier/lab/verified_sat/replay-2026-12-01/cases.tsv compared row by row with grok-dossier/lab/verified_sat/results.jsonl: 312 keys matched, 0 missing, 312 identical LRAT digests, 312 VERIFIED UNSAT verdicts; the replay driver grok-dossier/lab/verified_sat/replay-2026-12-01/verify.py', 'cite the replay archive beside the original receipts wherever the 312 upper bounds are claimed, and keep the certificates page counting all three archives', 'accepted', 'computer-assisted')
add('MC36', 'conflict', 'Everything', "The kernel-checked theorem Erdos142Patched.CertificateGap.four22_density_bracket still derives the superseded bracket 11/27 \u2264 beta_4(22) \u2264 23/55, while the atlas has since established beta_4(22) = 16/39. The theorem is true of the certificate it was stated over and remains a valid statement about that certificate; it is not the current value. A front door that quotes it as the cutoff-22 bracket reads a superseded bound as current.", "lean/CertificateGap.lean:185 four22_density_bracket; lean/Cutoff22Induction.lean:185; BOUND_ZOO.csv AST422 (16/39); lab/cutoff22-future/README.md", "restate the theorem with the sharper bound or annotate it as historical, so the published bracket and the current value cannot be confused", "open", "verified")

add('MC37', 'bug', 'Meta', 'The spelling rule asked for the typeset Erdős in prose, and it also asked for it in a file name. The Lean index lists lean/Erdos142Patched.lean, neon4-dossier/lean/Neon4Erdos142 and the lake target lean_lib Erdos142Patched, and a rule that wanted to rename those would break the paths it names. The rule now applies to prose and to a link label, and skips a name that carries digits or an underscore, which is what a file or a module is. The regression tests for a link label and for prose after a code span were kept and pass.', 'scripts/lint_math_prose.py ASCII_NAME; docs/LEAN_INDEX.md; lab/tests/test_lint_math_prose.py', 'keep the spelling rule applied to prose only, and add a file name case to the linter test so the distinction stays explicit', 'fixed', 'verified')

add("OP30", "gap", "Opposite",
    "P1 Proposition 5.22 (Maker-Breaker 3-AP game) is now kernel-proved for all N in zero-Mathlib Lean 4.35.0: Maker moving first wins iff N ≥ 5 and Maker moving second wins iff N ≥ 10, with game determinacy, board monotonicity, and a kernel refutation of the online encyclopedia threshold-12 claim (axioms [propext, Quot.sound] only, zero Classical.choice, 11 negative tamper controls).",
    "lean/MakerBreaker3AP.lean: maker_first_iff, breaker_first_iff, game_determined, encyclopedia_12_refuted; GR175; priority: unverified",
    "Extend kernel strategy certificates to Maker-Breaker 4-AP (threshold 17).", "fixed", "proof-checked")
add("OP31", "gap", "Everything",
    "Zero-Mathlib Lean 4.35.0 proves the general Z_2-factor doubling law alpha_4(Z_2 x G) = 2 alpha_4(G) for any finite group with no element of order 3, the cyclic index-2 upper bound alpha_4(Z_{2m}) ≤ 2 alpha_4(Z_m), exact two-sided optima for five of the eleven order-64 abelian groups (64, 48, 40, 40, 32), and kernel-checked witness lower bounds for all twelve order-64 groups including Z_64 ≥ 24 and H_4 ≥ 32.",
    "lean/Order64Abelian.lean: z2_doubling, cyclic_index2_upper, exact_Z2_6, exact_Z2_4xZ4, exact_Z2_3xZ8, exact_Z2_2xZ4_2, exact_Z2_2xZ16, lower_Z64_24, lower_H4_32; AHB04; priority: unverified",
    "Keep external RUP/C++20 upper proofs for the six non-doubled order-64 groups or formalize their orbit RUP checker in Lean.", "fixed", "proof-checked")
add("OP32", "gap", "Everything",
    "Complete exact 4-AP-free census across all 11 abelian groups of order 64 closes open issue OI07: alpha_4(Z_64) = 24 (unique minimum across all partitions of 6), verified by two independent routes (C++20 bitmask parity split over 14,768 size-13 even cosets and 78 AGL(1,Z_32) CaDiCaL DRAT/RUP proofs totaling 73,067 lines checked by stdlib lab/sat/verify_rup.py, plus RUP(Z_32 ≤ 13)). Also proves alpha_4(Z_4 x Z_16) = 26 via dual orthogonal y- and x-parity C++20 splits, separating it from Z_8^2 = 28 despite equal 1,632 4-AP count.",
    "lab/z64_control/order64_census.json; lab/z64_control/order64_parity_solver.cpp; lab/z64_control/verify_order64_census.py; OP64Z; OP64A; AHB04; priority: unverified",
    "MCode seat updates MC25 relabeling (E22); extend exact order-125 control for H_5 in [42,44].", "fixed", "computer-assisted")
add("OP33", "gap", "Everything",
    "P1 Proposition 5.8 (general stretched-exponential ratio r_3/r_m → 0 for 1/ceil(log_2 m) < theta with subpolynomial loss L(N) = (log N)^{o(1)}, specializing to Raghavan m ≥ 65, Bloom-Sisask m ≥ 513, Kelley-Meka m ≥ 4097) and P1 Proposition 5.16 (unconditional exact formula for FV142B.maxCard k N for all k ≥ 3 and 1 ≤ N ≤ 2k) are kernel-proved in Lean 4.33.1 + Mathlib with standard axioms only.",
    "grok-dossier/lean-ci/proofs/GrokProp58.lean: prop5_8_general, prop5_8_raghavan, prop5_8_bloom_sisask, prop5_8_kelley_meka, cor5_9_raghavan; grok-dossier/lean-ci/proofs/GrokProp516.lean: prop5_16; GR184",
    "Run grok-lean-mathlib CI across all 27 files in 5 waves.", "fixed", "proof-checked")
add("OP34", "bug", "Formal",
    "Kernel-proved formalization bug E33 in grok-dossier/lean-ci/proofs/GrokU.lean:51: GrokU.feasible restricted pair-lifted ap2Val constraints to intra-AP pairs {u,v} ⊆ {a,b,c} instead of all pairs u < v < N. Because the 4/7 symmetric moment vector satisfies GrokU.feasible for every N, GrokU.U N ≥ 4N/7 and GrokU.U 17 < 17/2 is false for GrokU.U as written. GrokThm513.lean proves this barrier, defines the repaired full round-2 SA LP GrokU.UFull with all four Lemma 5.12 properties, proves a general sound rational dual-certificate verifier UFull_le_of_dualCert, kernel-checks the 116-term sa_N10.json certificate (UFull 10 ≤ 137/27 < 40/7 ≤ U 10), and proves the Fekete limit, block-cover induction for all N ≥ 17, and N ≤ 16 lower half.",
    "grok-dossier/lean-ci/proofs/GrokThm513.lean: grokU_four_sevenths_barrier, grokU_not_below_half, UFull_le_of_dualCert, UFull_ten_le, UFull_strictly_lt_GrokU_at_10, thm5_13_below_half_all_N, thm5_13_limit_of_N26, thm5_13_ge_half_le_16; grok-dossier/lean-ci/proofs/GrokU.lean:51; OP513U",
    "Keep GrokU.lean intact as evidence (E33); cite GrokU.UFull for all full round-2 SA theorems and consider kernel-checking larger N=17..26 certificates if a chunked kernel verifier is built.", "fixed", "proof-checked")
add("OP35", "gap", "Meta",
    "Pure-Python stdlib certified CDCL SAT solver (2-watched literals, 1-UIP clause learning, Sörensson-Biere minimization, EVSIDS, Luby restarts, RUP proof logging) paired with a completely independent 147-line stdlib RUP/DRAT verifier and 23 certified Erdős #142 receipts across r_k(N), f_{k,D}(n), and s_3(N), verified by 20 unit/cross-solver/negative tamper tests (29/29 in lab/sat/).",
    "lab/sat/cdcl_rup.py; lab/sat/verify_rup.py; lab/sat/certified_proofs.py; lab/sat/receipts.jsonl; lab/sat/test_rup_verifier.py",
    "Run python -B lab/sat/certified_proofs.py --verify and python -B -m unittest discover -s lab/sat in CI.", "fixed", "verified")
add("OP36", "bug", "Meta",
    "Repository audit repaired stale counts and claims in docs/SYSTEM_DESIGN.md (coverage row count, Thm 5.5/Cor 5.9/Thm 5.10-5.13/Prop 5.15-5.22, Mathlib wave count), added missing GitHub Pages workflow trigger paths in .github/workflows/pages.yml, and corrected a prose punctuation error in papers/suite/p1/src/11_open.md.",
    "docs/SYSTEM_DESIGN.md; .github/workflows/pages.yml; papers/suite/p1/src/11_open.md",
    "Keep SYSTEM_DESIGN.md and pages.yml synchronized whenever new Lean waves or certificate folders land.", "fixed", "verified")
add("NW9F1", "bug", "Everything",
    "Fixed silent false-positive bug in lab/sat/bruteforce.py:39 (has_progression / is_ap_free): the loop shifted by d on every iteration instead of j*d, erroneously flagging any 2-term pair separated by d ≤ (n-1)/(k-1) as a forbidden k-AP for all k ≥ 3. Replaced with mask >> (j * d) and added regression tests in lab/sat/test_sat_kit.py covering k = 3, 4 witnesses and the E19 counterexample.",
    "lab/sat/bruteforce.py:34-40; lab/sat/test_sat_kit.py:test_ap_free_accepts_adjacent_pairs_for_k_ge_3",
    "Keep every witness checked by bruteforce.is_ap_free in smoke.py and test_sat_kit.py.", "fixed", "verified")
add("NW9F2", "bug", "Meta",
    "Fixed live site and CI defects: (1) duplicate dict key seat_conflicts in site/dossier.py:124,129 caused seats/opus/CONFLICTS.tsv to render 53 rows instead of 570 (renamed to opus_seat_conflicts); (2) lean_fence project count in site/dossier.py:119 counted '(none)' as a 4th Lake project (actual: 3); (3) unbackticked ascii-Erdős tag in grok-dossier/HANDOFF_t28u.md:15 tripped grok-papers-check lint; (4) restored missing diagrams.html and principles.html colophon links in site/build_site.py:988 and initialized best_model = () in lab/sat/solve.py:63.",
    "site/dossier.py; site/test_dossier.py; site/build_site.py; grok-dossier/HANDOFF_t28u.md; lab/sat/solve.py",
    "Run unittest discover -s site and lint_math_prose.py --check on every site and handoff edit.", "fixed", "verified")
add("NW9F3", "gap", "Formal",
    "Kernel-proved P1 Lemma 5.2 (general strict-prefix reduction for arbitrary k, D, p, q, M; purely constructive axioms [propext, Quot.sound], zero Classical.choice), general Theorem 5.4 finite certificate inequality, and independent zero-Mathlib Proposition 5.16 (r k N for all k ≥ 3 and 1 ≤ N ≤ 2k plus refutes_op01_even refuting E19 for all even k ≥ 4) directly against `Erdos142Patched.r` in Lean 4.35.0, passing leanchecker with zero sorry and zero native_decide.",
    "lean/StrictPrefixReduction.lean: strict_prefix_reduction, affine_bound_of_strict_prefix, r_bound_of_strict_prefix, density_le_of_strict_prefix; lean/OppositeRegime.lean: prop_5_16, refutes_op01_even; lean/VerifyFiniteAxioms.lean; arXiv:0907.2831; E19",
    "Maintain both zero-Mathlib and Mathlib proofs in CI.", "fixed", "proof-checked")
add("NW9F4", "gap", "Formal",
    "Kernel-proved complete P1 Theorem 5.10 (SA_1(N) = 4N/7 for all N ≥ 11 and SA_1(10) = 166/29) in zero-Mathlib Lean 4.35.0: all 15 exact rational duals N = 3..17, all 6 non-uniform primals, uniform 4N/7 witness, and strong block induction, verified by leanchecker with standard axioms only.",
    "lean/SheraliAdams1.lean: dual_sound_linear, primal_sound_sa1; lean/SheraliAdams1Certs.lean: sa1_upper_3..17, sa1_upper_ge_11, thm_5_10; lab/astra_sa_blocks/; lean/VerifyFiniteAxioms.lean",
    "Keep dual_sound_linear and SheraliAdams1Certs in lean-neon4 CI.", "fixed", "proof-checked")
add("NW9F5", "gap", "Formal",
    "Kernel-proved complete P1 Theorem 5.11 (closing the last open coverage row in grok-dossier/lean-coverage/coverage.tsv) in zero-Mathlib Lean 4.35.0: equality SA_1^+(N) = SA_1(N) for 1 ≤ N ≤ 14 (rank-1 integral, mod-7 odd-modulus PSD, and exact integer SOS at N = 8, 10), strict separation SA_1^+(N) < 4N/7 for every N ≥ 15 (7 kernel-checked PSD duals plus stride-7 induction), 15-site bracket 25/3 ≤ SA_1^+(15) ≤ 433/51, all-size window sandwich (N+1)/2 ≤ SA_1^+(N) ≤ (N+L-1)(L+1)/(2L), and exact rational limiting density 1/2, verified by leanchecker plus live negative tamper rejection in lean/NegativeTamperTest.lean.",
    "lean/PSDSeparationTheory.lean: cauchy_schwarz_int, integral_psd_feasible, mod_odd_psd_feasible, sos_psd_feasible, uniform_psd_lower, psd_window_upper; lean/PSDSeparation.lean: thm_5_11; lean/NegativeTamperTest.lean; lab/astra_psd_onset/; lab/astra_psd_cut/",
    "Run leanchecker PSDSeparation and verify NegativeTamperTest.lean fails in CI.", "fixed", "proof-checked")
add("NW9F6", "gap", "Formal",
    "Zero-Mathlib Lean 4.35.0 suffix-pruned exact enumerator (lean/MaxCardBitmask.lean) proves `Erdos142Patched.r` 3 N = A003002(N) for every 0 ≤ N ≤ 44 in 23 s and under 300 MB RAM inside default CI (overcoming the 7.22–11.14 GiB Mathlib memory wall at N = 24), paired with zero-Mathlib core-Lean round-2 Sherali–Adams block reduction (lean/SA2DualSoundness.lean) proving unconditional U(N) ≥ N/2 for 1 ≤ N ≤ 16, U(N) < N/2 for all N ≥ 17 from the 12 certified block bounds, and limiting density ≤ 123372457/260000000.",
    "lean/MaxCardBitmask.lean: noExt3_sound, r3_table_0_to_44; lean/SA2DualSoundness.lean: sa2_ge_half_le_16, sa2_below_half_all_ge_17, sa2_limiting_density_26; OEIS A003002; grok-dossier/lean-ci/proofs/TABLE_SLICE_MEASUREMENTS.tsv",
    "Extend zero-Mathlib kernel table further if faster bitmask pruning is needed for N ≥ 45.", "fixed", "proof-checked")
add("NW9F7", "gap", "Meta",
    "Upgraded lab/sat/ computational speed and certification: occurrence-list BCP plus cardinality forcing sped up stdlib dpll.py 27.3x on N=20, k=3 (0.0518s to 0.0019s); precomputed prefix bitmasks plus suffix-cap pruning sped up bruteforce.py 6x on N=24 (0.0326s to 0.0055s); added zero-dependency full DRAT (RUP + RAT + deletion) verifier lab/sat/drup.py, cyclic Z/pZ and saturation s_k(N) CNF encoders, solve.py/smoke.py --certify mode, and 22 live-replayable DRAT receipts in lab/sat/drup_receipts.json (33/33 unit and tamper tests passing).",
    "lab/sat/dpll.py; lab/sat/bruteforce.py; lab/sat/drup.py; lab/sat/encode.py; lab/sat/solve.py; lab/sat/certify_suite.py; lab/sat/drup_receipts.json; lab/sat/test_sat_kit.py",
    "Keep lab/sat/smoke.py --certify and lab/sat/certify_suite.py --check running in CI.", "fixed", "verified")

with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:
    w = csv.writer(f, delimiter="\t", lineterminator="\n")
    w.writerow(["id", "class", "zone", "finding", "evidence", "next", "status", "label"])
    w.writerows(F)

print(f"BOUND_ZOO.csv: {len(BOUNDS)} rows")
print(f"ZONES.csv: {sum(len(z[3]) for z in ZONE_DEFS)} rows")
print(f"PORTALS.csv: {len(PORTALS)} rows")
print(f"FINDINGS.tsv: {len(F)} rows")

# Keep the generated issue/errata summaries in lockstep with FINDINGS.tsv and
# the other TSV inputs. Authors who run this script and commit its diffs then
# ship a current register. The novelty-gate still requires the committed
# summaries to match, so a stale copy remains a hard failure.
import subprocess
import sys
subprocess.check_call([sys.executable, str(ROOT / "grok-dossier/tools/make_open_issues.py")])
