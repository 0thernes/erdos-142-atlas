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
    ("ASB10", "beta_3([27])", "2/7 <= beta_3([27]) <= 517/1746 < 8/27", "Codex atlas 2026", "two-sided", "all sequences; quantitative strict drop", "computer-assisted", "lab/astra_step27/README.md; lab/astra_step27_lower/README.md"),
    ("ASB08", "gamma_(p+1)(2), p odd prime", "(p-1)/p, attained at {1,2}", "Codex atlas 2026", "exact", "prime-successor progression lengths", "derived", "seats/astra-pair-formulas.md"),
])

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
    "All": "three flows N,D,k; commutation is #142",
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

with (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:
    w = csv.writer(f, delimiter="\t")
    w.writerow(["id", "class", "zone", "finding", "evidence", "next", "status", "label"])
    w.writerows(F)

print(f"BOUND_ZOO.csv: {len(BOUNDS)} rows")
print(f"ZONES.csv: {sum(len(z[3]) for z in ZONE_DEFS)} rows")
print(f"PORTALS.csv: {len(PORTALS)} rows")
print(f"FINDINGS.tsv: {len(F)} rows")
