#!/usr/bin/env python3
"""Generate the canonical tables for the Erdős #142 atlas.

Run:  python scripts/gen_tables.py
Writes: BOUND_ZOO.csv, ZONES.csv, PORTALS.csv, FINDINGS.tsv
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
    ("B006", "k=3", "r_3(N) <= N (log log N)^5 / log N", "Sanders 2011", "upper", "log barrier", "verified", "Ann. Math. 174"),
    ("B007", "k=3", "r_3(N) = O(N / log log N)", "Roth 1953", "upper", "first nontrivial", "verified", "J. London Math. Soc. 28"),
    ("B008", "k=3", "r_3(N) >= N exp(-(2 sqrt(ln(24/7))+o(1)) sqrt(ln N))", "EHPS 2024", "lower", "EHPS construction, natural logs", "reported", "arXiv 2406.12290"),
    ("B009", "k=3", "r_3(N) >= N 2^(-(2 sqrt(log_2(24/7))+o(1)) sqrt(log_2 N))", "EHPS 2024", "lower", "base-2 form of B008", "reported", "arXiv 2406.12290"),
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
    ("B032", "cap set F_3^n", "2.2^n <= r_3(F_3^n) <= 2.756^n", "Edell; Ellenberg-Gijswijt", "bounds", "exact base open", "reported", "Annals 2017"),
    ("B033", "sum-free", "max = ceil(N/2)", "classical", "exact", "top half / odds", "verified", "folklore"),
    ("B034", "Sidon", "F_2(N) ~ sqrt(N)", "Erdős-Turán", "exact asymptotic", "constant 1", "verified", "classical"),
    ("B035", "R(3,k)", "R(3,k) ~ k^2/log k", "Ajtai-Komlós-Szemerédi", "exact asymptotic", "constant 1", "verified", "classical"),
    ("B036", "no-three-in-line", "n <= max <= 2n", "classical", "bounds", "exact open", "verified", "classical"),
    ("B037", "distinct distances", "Omega(N/log N) <= D(N) <= O(N/sqrt(log N))", "Guth-Katz etc.", "bounds", "exponent open", "reported", "Annals 2015"),
    ("B038", "van der Waerden W(2,k)", "exponential bounds", "classical", "bounds", "exact open", "verified", "classical"),
    ("B039", "Hales-Jewett density", "solved (qualitative)", "Polymath 2016", "theorem", "exact open", "verified", "Annals 2017"),
    ("B040", "Kakeya finite field", "solved", "Dvir 2009", "theorem", "real case open", "verified", "JAMS 2009"),
    ("B041", "Ruzsa translation-invariant", "generic power-law", "Ruzsa", "conjecture", "AP equation degenerate", "reported", "Ruzsa 1993"),
    ("B042", "order of magnitude", "unknown for any k", "open", "open", "fine log-power open", "verified", "erdosproblems.com/142"),
    ("B043", "k=3,D=14..18", "beta_3(14)=beta_3(15)=beta_3(16)=beta_3(17)=beta_3(18)=6/19", "canonical lab 2026-11-29/30", "bounded-difference", "new exact certificates; 6/19 plateau D=13..18; D=18 graph has 7,207,773 states = I_3(36)", "computer-assisted", "lab/out/beta3_D14..18.json"),
    ("B044", "k=3,D=19", "maximum density over words of period 1 through 68 is 8/27, attained at period 27", "cross_model_audit + period19.py", "bounded-difference", "period-bounded optimum; the period-27 witness gives the unrestricted lower bound 8/27", "computer-assisted", "erdos142-opus-computation/cross_model_audit/results_period_check_D19.json and period19.py"),
    ("B052", "k=3,D=19..26", "beta_3(D) = 8/27 exactly for 19 <= D <= 26", "Neon4 Rust solver + independent Rust verifier + C++ replay", "bounded-difference", "the 6/19 -> 8/27 drop at D=19 is 10/513 ~ 0.0195; C++ verifier 14,273,328 vertices, 19,925,242 edges, 129 rounds; period-27 word 000001011010001000010000011, first progression at step 27", "computer-assisted", "lab/neon_plateau_replay/README.md"),
    ("B045", "k=3", "I_3(N) exact to N=32; log2 I_3/r_3 in [1.60,1.78] at N=20..32", "canonical lab + Neon4", "entropy", "counting bridge data", "computer-assisted", "lab/out/entropy.json"),
    ("B046", "k=3", "|states(beta_3(D))| = I_3(2D) for D=1..16", "canonical lab (two implementations)", "identity", "state-space identity", "computer-assisted", "lab/out/results.json state_identity"),
    ("B047", "k=3", "r_3 exact to N=152 (C solver); max-set counts = OEIS A262347 to N=108", "opus track", "exact", "extends OEIS 211? no: 152 < 211; counts extend A262347", "reported", "erdos142-opus-computation/results"),
    ("B050", "k=3", "r_3(N) >= N exp(-C sqrt(log N)) eventually, for every C > 2 sqrt(ln(250/73)) = 2.219010118...", "555tery (Lean, Cairn C-58); replayed by Astra", "lower", "improves EHPS 2.220039; exponent stays 1/2; kernel-checked [propext, Classical.choice, Quot.sound]", "proof-checked", "seats/astra-constant-replay.md; github.com/555tery/quandle-orbit-series b5741cbf"),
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
    ("ASB10", "beta_3([27])", "2/7 <= beta_3([27]) <= 517/1746 < 8/27", "Codex atlas 2026", "two-sided", "all sequences; quantitative strict drop", "computer-assisted", "lab/astra_step27/README.md; lab/astra_step27_lower/README.md"),
    ("ASB08", "gamma_(p+1)(2), p odd prime", "(p-1)/p, attained at {1,2}", "Codex atlas 2026", "exact", "prime-successor progression lengths", "derived", "seats/astra-pair-formulas.md"),
])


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
    ("MCB01", "k=4,D=7", "beta_4(7) = 6/11", "MCode 2026-11-30", "bounded-difference", "first value past the published k=4 range (was D<=6); witness period 11, first progression at step 11", "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB02", "k=4,D=8", "beta_4(8) = 6/11", "MCode 2026-11-30", "bounded-difference", "k=4 plateau 6/11 at D=7..8; independent confirmation of MCB01", "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB03", "k=5,D=6", "beta_5(6) = 11/17", "MCode 2026-11-30", "bounded-difference", "first value past the published k=5 range (was D<=5); witness period 34", "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB04", "k=3,D=14..16", "beta_3(14) = beta_3(15) = beta_3(16) = 6/19 (independent confirmation of B043)", "MCode 2026-11-30 (third implementation)", "bounded-difference", "tropical max-plus cycle mean with potential certificate plus HiGHS cyclic MILP; agrees with B043 and with the period-19 word 0000000101001100101", "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB05", "cyclic Roth function cap_3(Z_p)", "cap_3(Z_p) computed exactly for 3 <= p <= 60 (59 periods) by HiGHS MILP, plus p=177", "MCode 2026-11-30", "exact", "the Roth function of the cyclic group; needed to decide whether a bounded-difference extremizer is progression-free; cap_3(Z_27) = 8 matches the Neon period-27 witness (8 ones) independently", "computer-assisted", "mcode-lab/results/roth_escape.json; mcode-lab/results/roth_caps_cache.json"),
    ("MCB06", "k=3,D=12", "the extremizer of beta_3(12) = 56/177 is NOT 3-term-progression-free: it contains a step-13 triple; the best fully progression-free density at any period p >= 13 is cap_3(Z_19)/19 = 6/19; margin 56/177 - 6/19 = 2/3363", "MCode 2026-11-30", "bounded-difference", "Roth escape at D=12; the only cutoff in 1 <= D <= 16 whose extremizer is not progression-free", "computer-assisted", "mcode-lab/results/roth_escape.json"),
    ("MCB07", "k=3,D=1..16", "minimal realising period of the certified extremizer: 3,3,4,9,9,9,9,9,10,11,12,177,19,19,19,19", "MCode 2026-11-30", "bounded-difference", "the period can jump 9 -> 177 -> 19; a witness search bounded at 40 cannot see the D=12 optimum", "computer-assisted", "mcode-lab/results/roth_escape.json"),
])

BOUNDS.append(("AML2B", "k=3, steps [19] union {21,27}", "beta <= 384/1321",
               "Codex atlas 2026", "upper", "neighbor-conditioned run counts, all 19,925,242 edges",
               "computer-assisted", "lab/astra_multilag/local_result.json; lab/astra_multilag/README.md"))

with (ROOT / "BOUND_ZOO.csv").open("w", newline="", encoding="utf-8") as f:
    w = csv.writer(f)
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
    w = csv.writer(f)
    w.writerow(["zone", "lens", "core_question", "yield", "status", "key_findings"])
    for zone, question, yield_, lenses in ZONE_DEFS:
        for lens in lenses:
            w.writerow([zone, lens, question, yield_, "mapped", ZONE_FINDINGS[zone]])

# ---------------------------------------------------------------------------
# PORTALS
# ---------------------------------------------------------------------------
PORTALS = [
    ("cap sets F_3^n", "polynomial method; slice rank; 2.2^n vs 2.756^n", "near", "theorem", "low", "compare exponent bases"),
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
]
with (ROOT / "PORTALS.csv").open("w", newline="", encoding="utf-8") as f:
    w = csv.writer(f)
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
add("B07","blindspot","Weird","Lower-bound constant 2.667 not optimal; no systematic optimization.","Kalai 2024","search","open","reported")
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
add("M18","gap","Irrational","No constant optimization.","2.667","search","open","derived")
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
add("C13","issue","Everything","b-file CC-BY-NC.","OEIS","attribute","open","verified")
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
add("X21","issue","Everything","License choice.","build-standard","MIT/CC","open","derived")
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
add("AS19","gap","Unknown","Cutoff 27 has 2/7 <= beta_3([27]) <= 517/1746, strictly below the 8/27 plateau.",sparse_note+" A7; lab/astra_step27/README.md","exact value undetermined","open","computer-assisted")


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
add('GR43','blindspot','Unusual',"Tao's crowdsourced optimization-constants page has entries for cap sets etc. but no 'Behrend constant' (best c in r_3(N) >= N exp(-c sqrt(log N)), currently 2.220039 natural). Proposing an entry upstream is an owner decision only. Update: the best proved coefficient is now 2 sqrt(ln(250/73)) = 2.219010 (555tery, Lean, B050; unrefereed), improving EHPS 2.220039. Draft upstream text: /workspace/erdos142/upstream_tao.md (owner decision).",'seat R43 (seats/grok-report.md); fetch/optprob.html','owner decides','open','verified')
add('GR44','issue','Bizarre',"PORTALS 'game theory' row is about strategic/economic games, not positional (Maker-Breaker/Hales-Jewett-Erdos-Selfridge) games, which are the actually load-bearing combinatorial-game portal (R41).",'seat R44 (seats/grok-report.md); PORTALS.csv (overlaps R41)','add positional-games row type=theorem','open','derived')
add('GR45','issue','Meta','FINDINGS S07 is classed error but describes two defensible conventions (a disagreement); by AGENTS definitions it is a conflict.','seat R45 (seats/grok-report.md); FINDINGS S07 (overlaps S07)','reclass','open','derived')
add('GR46','concern','Uncanny Valley','Base-rate calibration: the OpenAI preprint listing has 761 entries; at that volume, per-paper human verification is impossible and a single headline claim (exp(-c(log N)^eps) for all k) should stay paper-only until digested. The atlas sometimes cites the headline without the label.','seat R46 (seats/grok-report.md); fetch/openai_preprints.txt (761 entries); fetch/oai_paper.pdf (198 pp, sha256 481eaf77..c59be) (overlaps B04, B28)','label every mention','open','verified')
add('GR47','error','Unreasonable',"Behrend's 1946 construction shape N exp(-2.3548 sqrt(log N)) (constant 2 sqrt(2 ln 2)) is already REFUTED as an asymptotic formula for r_3: EHPS gives r_3 >= N exp(-(2.220039+o(1)) sqrt(log N)), which is larger by exp(0.13 sqrt(log N)) -> infinity. So 'Behrend is the answer' cannot mean Behrend's formula; at most the exponent 1/2. Since B050 (555tery, proof-checked replay) the best lower-bound coefficient is 2.219010, so the margin is even larger.",'seat R47 (seats/grok-report.md); lab/g6_formula_screen.json; BOUND_ZOO B008',"fix wording in ATLAS 'Behrend optimal' passages",'open','derived')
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
add('GR70','concern','Uncanny Valley',"Trust boundary of this seat's own certificates: drat-trim verifies that the CNF (hash recorded) is UNSAT, and witnesses are re-checked in plain Python, but faithfulness of the CNF to 'AP-free subset of [N] of size >= r+1' rests on the 3-clause-per-AP encoding plus pysat CardEnc (sequential counter). That encoder is unverified code. A certificate is only as good as its encoding audit.",'seat R70 (seats/grok-report.md); lab/g2_sat_cert.py; lab/README.md (overlaps R39)','second independent encoder (e.g. totalizer vs seqcounter) and compare CNF-level results','open','derived')
add('GR71','issue','Anything',"Neon C13 and this seat's G3 both compute the Maker-Breaker game with Maker needing a k-AP; neither handles the Avoider-Enforcer or Waiter-Client versions, which are the 'opposite' games relevant to forcing APs. Uncomputed.",'seat R71 (seats/grok-report.md); lab/g3_maker_breaker.py (overlaps neon C13, R41)','compute Avoider-Enforcer thresholds','open','derived')

add("AS20","problem","Opposite","Minimum saturated four-term-free size is 7 throughout [12,16] and 8 throughout [17,20], with three minimizers at 20.","seats/astra-saturation4.md","larger intervals and growth rate open","accepted","computer-assisted")

add("ASPB1","problem","Distorted","For steps 1..19 forbidden, T27 >= 55|A|-16N-224 for an N-site word. Forbidding step 27 gives limiting density <=16/55.","lab/astra_phase_breaks/README.md; seats/astra-sparse-differences.md A8","exact cutoff-27 optimum open","accepted","computer-assisted")
add("ASPB2","blindspot","Strange","Density-maximizing infinite words can switch between maximizing orbits with zero-density phase breaks.","seats/astra-periodic-stability.md","retain invariant measures and interval quantifiers","accepted","derived")

add("ASPB3","gap","Weird","Two unconditioned run counts gave beta_3([27]) <= 25/86 and interval width 3/602. AML2 improves the upper bound using adjacent-site information.","lab/astra_phase_breaks/README.md; seats/astra-sparse-differences.md A9","exact value open","open","computer-assisted")

add('MC01', 'error', 'Illogical', 'The cyclic Roth function cap_3(Z_p) is OVER-counted for even p unless the degenerate difference d = p/2 is included: for even p the family d = p/2 is the genuine integer progression x, x+p/2, x+p with residues r, r+p/2, r, so the constraint x_r + x_{r+p/2} + x_r <= 2 forbids x_r = x_{r+p/2} = 1. Forbidding only d <= floor((p-1)/2) reported cap_3(Z_14) = 6 (truth 4) and cap_3(Z_18) = 8 (truth 5), and would have manufactured a spurious Roth escape at every cutoff. Caught by cross-checking the caps against the certified beta_3(D) values, since a cap larger than a certified optimum is impossible. The earlier bounded-difference computations are NOT affected: they forbid actual integer differences 1..D, which include p/2 whenever p/2 <= D.', 'seat MC01 (seats/mcode-report.md); mcode-lab/probe/mcode_roth_escape.py cap3_of_zp; mcode-lab/results/roth_caps_cache.json', "keep the fix; add a cap-vs-certified-optimum assertion to the probe's self-test", 'fixed', 'computer-assisted')
add('MC02', 'gap', 'Distorted', 'No exact value of the cyclic Roth function cap_3(Z_p) existed in the atlas, so there was no way to ask whether the D-flow extremizers are genuine 3-term-progression-free sets or only locally free. Now computed exactly for 3 <= p <= 60 (59 periods) by HiGHS MILP, with p=177 attempted.', 'seat MC02 (seats/mcode-report.md); mcode-lab/results/roth_caps_cache.json', 'extend past p=60; the p=177 solve did not close in the available time', 'open', 'computer-assisted')
add('MC03', 'gap', 'Distorted', 'ROTH ESCAPE: for every cutoff 1 <= D <= 16 except D = 12 the certified extremizer of beta_3(D) is a genuine 3-term-progression-free set (its first progression difference equals its period) and its density is exactly cap_3(Z_p)/p at the optimal period. At D = 12 it is NOT: the extremizer has 56 residues in Z_177 and CONTAINS a 3-term progression of common difference 13, while the best fully progression-free density at any period p >= 13 is cap_3(Z_19)/19 = 6/19. Margin 56/177 - 6/19 = 2/3363, the same quantity as the known micro-drop. So the local density function is a SHADOW of r_k(N), not a rescaled copy: as D grows the local optimum exploits the small-difference restriction instead of Roth-type avoidance.', 'seat MC03 (seats/mcode-report.md); mcode-lab/results/roth_escape.json; BOUND_ZOO MCB05, MCB06; ATLAS.md sec 3.3 (the step-13 fact was already visible there, but never quantified against the Roth function)', 'state the dichotomy in ATLAS.md 3.3; it is the sharpest available evidence that the D-flow and the N-flow are different objects', 'open', 'computer-assisted')
add('MC04', 'issue', 'Distorted', 'Three of the nineteen recorded higher-density witnesses in erdos142-codex-computation/constraint_cores.json are VALID but NOT TIGHT: family (2,3,4,7,8) has a witness of density 5/11 while the true density is 6/11; family (2,3,6,7,8) has a witness of density 1/2 (period 14) while the true density is 10/19 (period 19); family (3,4,5,6,7,8) has a witness of density 5/11 while the true density is 6/11. The stored verifier only checks that a witness is admissible and exceeds 4/9, so it cannot detect this. Better witnesses are supplied.', 'seat MC04 (seats/mcode-report.md); mcode-lab/results/frontier_classification.json; erdos142-codex-computation/constraint_cores.json', 'add a tightness check to the constraint_cores verifier and refresh the three witnesses', 'open', 'computer-assisted')
add('MC05', 'blindspot', 'Unknown', "A bounded-period witness search is a LOWER-BOUND DEVICE: a periodic witness of density c/p proves only beta_k(D) >= c/p, so widening the search can never raise a recorded optimum whose exact value is already certified. The earlier short-witness search (periods 1..14) therefore cannot decide the question it was used to decide, and the same holds for the atlas's own period-bounded D=19 attempt, whose output lab/out/beta3_D19.json is empty while BOUND_ZOO B052 asserts the exact value 8/27 for D=19..26 from a different engine (Neon4 Rust solver). Two routes, one of which fails in-repo.", 'seat MC05 (seats/mcode-report.md); mcode-lab/results/roth_escape.json; lab/out/beta3_D19.json (empty) and lab/out/beta3_D19.err; BOUND_ZOO B044, B052', "say 'lower-bound device' wherever a bounded search is cited as a decision procedure", 'open', 'derived')
add('MC06', 'gap', 'Distorted', 'The published bounded-difference table stops at k=4, D=6 and k=5, D=5, so alpha_4(7), alpha_4(8) and alpha_5(6) were simply absent. Now: alpha_4(7) = alpha_4(8) = 6/11 and alpha_5(6) = 11/17, each with a potential certificate and a brute-force re-checked witness.', 'seat MC06 (seats/mcode-report.md); BOUND_ZOO MCB01, MCB02, MCB03', 'extend k=4 to D=9 and k=5 to D=7 when memory allows', 'open', 'computer-assisted')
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
add("AML2", "gap", "Weird", "Conditioned markers give beta_3([19] union {21,27}) <= 384/1321. The exact consecutive cutoff-27 density stays between 2/7 and 384/1321.", "lab/astra_multilag/README.md", "gap 46/9247", "open", "computer-assisted")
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

with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:
    w = csv.writer(f, delimiter="\t")
    w.writerow(["id", "class", "zone", "finding", "evidence", "next", "status", "label"])
    w.writerows(F)

print(f"BOUND_ZOO.csv: {len(BOUNDS)} rows")
print(f"ZONES.csv: {sum(len(z[3]) for z in ZONE_DEFS)} rows")
print(f"PORTALS.csv: {len(PORTALS)} rows")
print(f"FINDINGS.tsv: {len(F)} rows")
