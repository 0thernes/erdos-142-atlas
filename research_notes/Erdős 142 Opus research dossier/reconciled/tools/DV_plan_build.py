# -*- coding: ascii -*-
"""DV_plan_build.py -- renders reconciled/DV_plan.md (delta update, triage role).

AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (delta update, triage), 2026-12-01 PT.

What it does (read-only on everything outside our folders):
  * holds the triage data: the raw advance ids reported by the eleven delta readers,
    the merged distinct advances (DA rows), the selected checks and the reasons for
    every advance not selected;
  * runs read-only pre-checks (git show at CUT, SHA-256 of our own files, the Lean
    replay receipts passed with --receipts) and asserts them;
  * generates every count printed in the plan and asserts the bookkeeping
    (each raw item maps to a DA row, each DA row has a disposition, at most 16 checks,
    checks ordered by importance);
  * writes the Markdown plan (--out) and a JSON copy of the checks (--json).

Usage (from anywhere):
  py -3.12 -B DV_plan_build.py --receipts <lean replay work dir> --stamp "YYYY-MM-DD HH:MM"
         --out <path to reconciled/DV_plan.md> --json <path for the schema json>
Only plain ASCII is used in this file; the notes folder name is built with an escape.
"""
import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys

BASE = "d987d4dc2e20fb2fe99de6f43d66ee288b38039f"
CUT = "ee93511a59c48e3d012e2c9e012a917b5d8029d5"
NOTES_NAME = "Erd\u0151s 142 Opus research dossier"
NOTES_REL = "research_notes/" + NOTES_NAME
MODEL = "claude-opus-5-5"

HERE = pathlib.Path(__file__).resolve()
ROOT = HERE.parents[4]
NOTES = ROOT / "research_notes" / NOTES_NAME


def git_blob(path):
    r = subprocess.run(["git", "-C", str(ROOT), "show", CUT[:10] + ":" + path],
                       capture_output=True)
    if r.returncode != 0:
        raise SystemExit("git show failed for " + path + ": " + r.stderr.decode("utf-8", "replace"))
    return r.stdout


def sha(b):
    return hashlib.sha256(b).hexdigest()


# ---------------------------------------------------------------------------
# 1. Raw advance ids as the eleven readers reported them (task text), mapped to DA rows.
# ---------------------------------------------------------------------------
RAW = {
    "grok-dossier": {
        "A1": ["DA-01", "DA-02", "DA-04", "DA-16", "DA-23"], "A2": ["DA-25", "DA-26"],
        "A3": ["DA-28", "DA-31"], "A4": ["DA-32"], "A5": ["DA-10"], "A6": ["DA-19"],
        "A7": ["DA-49"], "A8": ["DA-33", "DA-34", "DA-35"], "A9": ["DA-38", "DA-39", "DA-44"],
    },
    "grok-seat-tsotchke-google": {
        "D2GS-A01": ["DA-33"], "D2GS-A02": ["DA-37"], "D2GS-A03": ["DA-38"], "D2GS-A04": ["DA-40"],
        "D2GS-A05": ["DA-49"], "D2GS-A06": ["DA-07"], "D2GS-A07": ["DA-31"], "D2GS-A08": ["DA-32"],
        "D2GS-A09": ["DA-25", "DA-26"], "D2GS-A10": ["DA-19"], "D2GS-A11": ["DA-44"],
        "D2GS-A12": ["DA-45"], "D2GS-A13": ["DA-54", "DA-55"], "D2GS-A14": ["DA-58"],
    },
    "papers-suite": {
        "D2PS-A1": ["DA-01", "DA-02", "DA-03"], "D2PS-A2": ["DA-16", "DA-17", "DA-18"],
        "D2PS-A3": ["DA-21", "DA-22"], "D2PS-A4": ["DA-33", "DA-34", "DA-35"], "D2PS-A5": ["DA-31"],
        "D2PS-A6": ["DA-44"], "D2PS-A7": ["DA-38"], "D2PS-A8": ["DA-32", "DA-10", "DA-28", "DA-29"],
        "D2PS-A9": ["DA-07"],
    },
    "papers-white": {
        "A1": ["DA-01", "DA-02"], "A2": ["DA-16", "DA-17", "DA-18"], "A3": ["DA-21", "DA-22"],
        "A4": ["DA-03"], "A5": ["DA-31"], "A6": ["DA-27", "DA-29"], "A7": ["DA-33", "DA-34", "DA-35"],
        "A8": ["DA-43"], "A9": ["DA-44"], "A10": ["DA-38"], "A11": ["DA-46", "DA-39", "DA-41", "DA-47"],
    },
    "release-compliance": {
        "A1": ["DA-01", "DA-02", "DA-03"], "A2": ["DA-17", "DA-18"], "A3": ["DA-21", "DA-22"],
        "A4": ["DA-27"], "A5": ["DA-32"], "A6": ["DA-41"], "A7": ["DA-42"],
        "A8": ["DA-33", "DA-34", "DA-35"], "A9": ["DA-31"],
    },
    "registers-findings": {
        "A1": ["DA-01", "DA-05"], "A2": ["DA-02"], "A3": ["DA-03"], "A4": ["DA-17", "DA-18"],
        "A5": ["DA-15", "DA-16", "DA-21", "DA-23"], "A6": ["DA-11", "DA-12"], "A7": ["DA-33"],
        "A8": ["DA-38"], "A9": ["DA-31"], "A10": ["DA-57"], "A11": ["DA-54"], "A12": ["DA-43"],
        "A13": ["DA-51"], "A14": ["DA-52"], "A15": ["DA-49"], "A16": ["DA-32"], "A17": ["DA-61"],
    },
    "registers-bounds-atlas": {
        "D2RB-A01": ["DA-17"], "D2RB-A02": ["DA-18"], "D2RB-A03": ["DA-01", "DA-02", "DA-03"],
        "D2RB-A04": ["DA-15", "DA-16", "DA-21", "DA-22", "DA-23"], "D2RB-A05": ["DA-11"],
        "D2RB-A06": ["DA-31"], "D2RB-A07": ["DA-33", "DA-34", "DA-35"], "D2RB-A08": ["DA-44"],
        "D2RB-A09": ["DA-53", "DA-56"], "D2RB-A10": ["DA-51"], "D2RB-A11": ["DA-43"],
        "D2RB-A12": ["DA-50"],
    },
    "astra": {
        "A1": ["DA-01", "DA-05"], "A2": ["DA-02"], "A3": ["DA-03"], "A4": ["DA-06"], "A5": ["DA-08"],
        "A6": ["DA-34"], "A7": ["DA-35"], "A8": ["DA-44"], "A9": ["DA-43"], "A10": ["DA-09"],
        "A11": ["DA-60", "DA-61"], "A12": ["DA-11"], "A13": ["DA-59", "DA-32"], "A14": ["DA-46"],
    },
    "lab-other": {
        "A1": ["DA-01", "DA-02", "DA-03"], "A2": ["DA-17", "DA-18"], "A3": ["DA-21", "DA-22"],
        "A4": ["DA-27"], "A5": ["DA-31"], "A6": ["DA-11"], "A7": ["DA-43"], "A8": ["DA-42"],
        "A9": ["DA-41"], "A10": ["DA-33", "DA-34"], "A11": ["DA-38"], "A12": ["DA-47"],
        "A13 (X2 note only)": ["DA-48"],
    },
    "neon": {
        "D2NE-A-1": ["DA-16", "DA-19", "DA-20"], "D2NE-A-2": ["DA-03"], "D2NE-A-3": ["DA-33"],
        "D2NE-A-4": ["DA-36"], "D2NE-A-5": ["DA-41"], "D2NE-A-6": ["DA-38"], "D2NE-A-7": ["DA-31"],
        "D2NE-A-8": ["DA-50"], "D2NE-A-9": ["DA-66"], "D2NE-A-10": ["DA-30"],
    },
    "mcode-opus": {
        "D2MO-A1": ["DA-23"], "D2MO-A2": ["DA-24"], "D2MO_A3": ["DA-11"], "D2MO-A4": ["DA-13"],
        "D2MO-A5": ["DA-14"], "D2MO-A6": ["DA-63"], "D2MO-A7": ["DA-62"], "D2MO-A8": ["DA-64"],
        "D2MO-A9": ["DA-65"],
    },
}

# ---------------------------------------------------------------------------
# 2. Merged distinct advances. disp: ("check", "NN") or ("not", reason).
#    Definitions of f_{k,D}, beta_k(D), cap_k, I_3, U, F, G, s_k are in section 2 of the plan.
# ---------------------------------------------------------------------------
DA = [
    ("DA-01", "Bounded differences, k=3: beta_3(27) = 2/7, with 7 f_{3,27}(n) <= 2n+30 for every n (30 least) and a period-28 lower word (residues 0,1,3,4,9,10,12,13).", ("check", "01")),
    ("DA-02", "Bounded differences, k=3: beta_3(28) = 8/29 (29 f <= 8n+136); beta_3(D) = 10/37 for 29<=D<=36 (37 f_{3,29} <= 10n+182); 10/39 for D=37,38 (39 f_{3,37} <= 10n+214); 3/13 for 39<=D<=51 (13 f_{3,39} <= 3n+85, period-52 word).", ("check", "01")),
    ("DA-03", "Bounded differences, k=3: 14/65 <= beta_3(D) <= 11/48 for 52<=D<=64 (48 f_{3,52}(n) <= 11n+317; period-65 words), so the 3/13 plateau ends at 51.", ("check", "01")),
    ("DA-04", "Bounded differences, k=3: replay of beta_3(D) for every D<=38 by the Grok seat (C and Python, state for state).", ("check", "01")),
    ("DA-05", "Bounded differences, k=3: at D=27 there are exactly two maximizing periodic orbits, both of least period 28, related by x -> 23x mod 28.", ("not", "Existence of the two listed period-28 orbits and the map x -> 23x were checked by our readers (D2RB K02; D2AS: Z/28 has two rotation classes of free 8-sets, none at periods 35, 42, 49). 'Exactly two' over all periods rests on Astra's orbit-closure graph and changes no table. Import: computer-assisted; uniqueness unverified.")),
    ("DA-06", "Bounded differences, k=3, 19<=D<=26: exactly 81 maximizing periodic orbits (2,187 two-of-three-lifts sets of Z/27); maximizing invariant measures form their simplex; an aperiodic maximizer can stay at density >= 7/27 from every periodic one; q positive-slack edges force at most 1516q+1515 edges off the cycles.", ("not", "Structural refinement of the first-edition plateau. D2AS reproduced the 2,187 free 8-sets in 81 rotation classes; the 14.3-million-state equality graph, the measure statement and the 1516q+1515 bound were not replayed and are not needed for any table. Import: computer-assisted (orbit count reproduced), rest unverified.")),
    ("DA-07", "Bounded differences, k=3: observed rule beta_3(D) = max over P > D of cap_3(Z_P)/P for 13<=D<=51; it fails at D=12 (56/177 > 6/19). Observation, no proof.", ("check", "09")),
    ("DA-08", "Step sets (variant of the variant): forbidding steps 1..19 and 27 gives density <= 16/55; steps 1..19, 21, 27 give <= 25/86 and <= 384/1321; a scalar run-count relaxation has exactly the optima 8/27, 16/55, 25/86.", ("not", "Superseded for the full cutoff 27 by DA-01. D2AS recomputed the orbit mixtures and multipliers; the potentials on all edges were not replayed. Keep as superseded rows.")),
    ("DA-09", "Cutoff doubling Q(D) = beta_3(2D)/beta_3(D): 25 exact values (81/104 at D=20..25), 189/260 <= Q(26) <= 99/128; slow variation of beta_k is equivalent to Q -> 1; O(sqrt H) large losses for triples.", ("not", "Arithmetic consequence of the ladder (DA-01..03); recomputed by D2AS and D2RB K25; the equivalence proof was read by D2AS. Import: derived (another model's file).")),
    ("DA-10", "Sandwich max_n r_3(n)/(n+D) <= beta_3(D) <= min over m <= 2D+1 of r_3(m)/m (our C2 Theorem A), a finite certificate inequality, and no power law for beta_3(D) (P1 and edition 2.1 Thms 5.3-5.5), with Lean proofs in GrokStatements, GrokSandwichLower and GrokThm55.", ("check", "07")),
    ("DA-11", "Roth escape, k=3, closed over all periods: max over p>=13 of cap_3(Z_p)/p = 6/19 (p=19) < 56/177 = beta_3(12), margin 2/3363; a Lean form conditional on two interval inequalities (CyclicDensity.lean).", ("not", "Already closed in our first edition (E142-G-1523); re-closed for every period by D2MO with its own exhaustive caps to p=63, the window bound r_3(64)/64 and the lift bound; Astra's short proof re-read by D2AS. The conditional Lean form adds nothing needed.")),
    ("DA-12", "cap_3(Z_p)/p <= beta_3(p-1) <= 8/27 for every p >= 20 (lift argument with the step-p/2 convention; GR90).", ("not", "Derived from first-edition values; consistent with A304884 (D2RF: the maximum over 20 <= p <= 79 is 8/27 at p=27, with equality). Import: derived.")),
    ("DA-13", "MCode's cyclic-cap cache for p=3..60 and p=177 (52 numbers and 7 nulls, while the text says '59 exact periods').", ("not", "Documentary. D2MO's own exhaustive search reproduces the 52 values and fills the 7 nulls; the '59 periods' wording is recorded as an error in D2MO_gaps.csv.")),
    ("DA-14", "Three of MCode's 19 stored witnesses are valid but not tight (5/11 -> 6/11, 1/2 -> 10/19, 5/11 -> 6/11).", ("not", "First-edition item (our C2 table); D2MO recomputed it.")),
    ("DA-15", "Bounded differences, k=4: beta_4(D) = 6/11 for 7<=D<=10 (11 f_{4,7}(n) <= 6n+28); D=9,10 lie beyond Raff-Zeilberger's printed D<=8.", ("check", "03")),
    ("DA-16", "Bounded differences, k=4: beta_4(11) = 27/56; beta_4(12) = beta_4(13) = 33/70; beta_4(D) = 8/17 for 14<=D<=16 and 5/11 for 17<=D<=21 (intercepts 215, 278, 68, 50).", ("check", "03")),
    ("DA-17", "Bounded differences, k=4: beta_4(22) = 16/39, with 39 f_{4,22}(n) <= 16n+236 for every n (236 sharp at n=34) and a period-78 word with 32 ones.", ("check", "03")),
    ("DA-18", "Bounded differences, k=4: beta_4(D) = 11/27 for 23<=D<=26, with 27 f_{4,D}(n) <= 11n+166 (sharp) and a period-27 word; beta_4(27) open.", ("check", "03")),
    ("DA-19", "Bounded differences, k=4: superseded upper bounds for beta_4(22): 7/16, 13/31, 18/43, 23/55 (lower bound 11/27).", ("not", "Superseded by DA-17. D2RF's plain runs reproduced the intercepts 82, 178, 248, 318. Keep as superseded rows (BOUND_ZOO has no supersession column, D2RB-G-014).")),
    ("DA-20", "Bounded differences, k=4: 'Roth escapes' at D=11..13: the optimal periodic words contain a 4-AP of step D+1, and the D-flow 'leaves the globally 4-AP-free regime' at three consecutive cutoffs (Neon C39).", ("not", "D2NE checked the witnesses' first forbidden steps (12 and 14). The claim that no globally 4-AP-free periodic word reaches these densities is argued only by comparison with 8/17, with no bound on cap_4(Z_p)/p over all p; recorded as a hole (section 5). Import: reported.")),
    ("DA-21", "Bounded differences, k=5: beta_5(D) = 16/25 for 7<=D<=24, with 25 f_{5,7}(n) <= 16n+96 (sharp at n=19) and a period-25 word.", ("check", "04")),
    ("DA-22", "Bounded differences, k=5: 5/9 <= beta_5(D) <= 5/8 for D=25,26, with 8 f_{5,25}(n) <= 5n+42 (sharp at n=94) and a period-27 word with 15 ones.", ("check", "04")),
    ("DA-23", "Bounded differences: beta_5(6) = 11/17 (period-34 word), beta_5(5) = 2/3, beta_6(1..4) and beta_6(4) = 4/5, replayed by the Grok seat and others.", ("not", "beta_5(6) = 11/17 is already in our report (E142-C-1718, own exact check); beta_5(5) and beta_6(1..4) are in Raff-Zeilberger's table (E142-C-1183); D2RF reran beta_5(5) and beta_6(4).")),
    ("DA-24", "MCode replications alpha_{4,7} = alpha_{4,8} = 6/11 and alpha_{3,13..16} = 6/19.", ("not", "These values are printed in Raff-Zeilberger's table (E142-C-1183); replication only.")),
    ("DA-25", "Lean: GrokFV.exists_free_not_summable (our step A3, block gluing) and GrokFV.variants_lower_of_erdos3 (bridge (a): formal-conjectures' erdos_3 statement implies variants.lower for every k>1), sorry-free.", ("check", "02")),
    ("DA-26", "Lean: GrokFV.three_noPowerLaw : FV142V.NoPowerLaw 3 (r_3 is not asymptotic to c N^alpha for any c>0), via rothNumberNat N <= r_3(N) <= rothNumberNat(N+1).", ("check", "02")),
    ("DA-27", "Lean: HistoricalFindings.maxCard_three_eq_rothNumberNat: Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N for every N, including 0.", ("check", "06")),
    ("DA-28", "Lean: GrokStmt.cor5_9_pointwise (unconditional: for every N>=1 the least of r_j/r_{j+1}, 3<=j<=64, is at most (r_3/r_65)^(1/62)) and GrokStmt.fixed_index_4096_from_estimates (conditional on the Kelley-Meka and O'Bryant estimates as hypotheses).", ("check", "07")),
    ("DA-29", "Other Lean statements of the delta: cutoff window and certificate-gap theorems, cutoff-22 block induction, Cutoff23Plateau, FiniteFrontier, five-term group maxima, SaturationEndpoints, OneThreeDensity, CyclicDensity, CutoffDoubling, patched positivity lemmas.", ("not", "Core-only Lean that the Lean-backlog pass built (lake build in lean/ succeeded, note 32); these prove implications from finite hypotheses that native programs discharge, so they add nothing beyond checks 01-04. Import: kernel-checked implications, finite hypotheses as in checks 01-04.")),
    ("DA-30", "Neon: 40 Lean theorems replayed by six checkers with a tamper test.", ("not", "Log-level replay by the Neon lane; its nanoda step printed an error while the script reports success (D2NE). Import: reported.")),
    ("DA-31", "Ratio question (the #142 page's remark on r_k/r_{k+1}): some fixed j in [3,4096] has r_j/r_{j+1} <= exp(-d (log N)^(1/12)) on a set of N of upper density >= 1/4094 (refereed inputs), hence liminf r_j/r_{j+1} = 0; with Raghavan's preprint j <= 64 and density >= 1/62; thresholds 65, 513, 4097; the full-limit inference fails for products.", ("check", "07")),
    ("DA-32", "Finite r_k(N): 312 nontrivial UNSAT proofs (k=3 N<=77, k=4 N<=67, k=5 N<=102, k=6 N<=80) accepted by drat-trim -> LRAT -> cake_lpr; 326 witnesses valid; Astra regenerated the DRAT traces and matched the CNF hashes with a second encoder.", ("not", "Not replayable here: the CNF and proof files are deleted or held in a private archive, drat-trim and cake_lpr are not installed and downloads are not allowed. D2GD parsed the logs (312 rows, 326 valid witnesses). The values coincide with OEIS and with our own exhaustive values where ranges overlap. Import: reported (log); trusted base the CNF encoder.")),
    ("DA-33", "Relaxation (not r_3): round-2 Sherali-Adams U(N) < N/2 for N=17, 20..26 by integer dual certificates; by subadditivity U(N) < N/2 for all N>=17 and lim U(N)/N <= 123372457/260000000 = 0.47450945 (Neon's earlier bound 0.480612).", ("check", "11")),
    ("DA-34", "Relaxation (not r_3): the full first-round Sherali-Adams lift has F(N) = 4N/7 for N=7, 9 and all N>=11, F(8) = 60/13, F(10) = 166/29.", ("check", "11")),
    ("DA-35", "Relaxation (not r_3): PSD first lift (N+1)/2 <= G(N) <= (N+L-1)(L+1)/(2L), limiting density 1/2, first strict gap with F at N=15; order-two Boolean moment bound below N/2 from N=17 with limit <= 0.403162.", ("not", "The rational Gram and PSD certificates need an exact positive-semidefiniteness checker; lower priority than check 11. D2AS re-derived the window algebra and D2PS the printed arithmetic. Import: computer-assisted, certificates unverified.")),
    ("DA-36", "Relaxation (not r_3): Neon's SA_2^full >= 4N/7 with equality at N=7, 9, 11..20 and a strict chain LP_1 > SA_2^full > SoS_2.", ("not", "D2NE's own LP reproduced all 18 rows for N=3..20; Neon's Lean proves feasibility of a hand-listed constraint set only (XNE-G-052 open). Import: numerical.")),
    ("DA-37", "Tooling: Eshkol (exact rational Scheme dialect) and Rosette receipts replay the SA certificates; a mutant certificate is refused.", ("not", "Tooling, independent of the generator but not of the specification (D2GS); check 11 uses our own verifier instead.")),
    ("DA-38", "Counting: top-coefficient log-concavity c_{r-1}^2 >= c_r c_{r-2} of the 3-AP-free independence polynomial fails exactly at N = 58, 59, 63, 64, 65, 74 for N <= 92.", ("check", "12")),
    ("DA-39", "Games: Maker-Breaker 3-AP thresholds 5 and 10, 4-AP thresholds 13 and 17 (N <= 18); group-AP tables.", ("not", "The k=3 thresholds are already in our report (section 8.3, Neon data); D2GD and D2GS reproduced the k=3 and k=4 thresholds with their own solvers. Side topic.")),
    ("DA-40", "Counting: for n <= 40 the sizes of inclusion-maximal 3-AP-free subsets of {0..n-1} form an integer interval.", ("not", "D2GS reproduced all 169 rows and the file hash with its own enumeration. Side topic.")),
    ("DA-41", "Saturation: for k >= 4 an inclusion-maximal k-AP-free set of size s in [N] has N <= s^2 (N <= s(s-1)+1 for odd s); s_4(N) >= ceil(sqrt N), s_4(5^t) <= 3^t and exact s_4(1..44) (Neon); the k=3 Theta(sqrt N) bound is attributed to Csajbok-Nagy.", ("check", "13")),
    ("DA-42", "Sparse differences: with only steps 1 and 3 forbidden (three terms), f(n) = ceil(4n/7) except f(5) = 4, 7f <= 4n+8 sharp; pair formulas; transfer theorem.", ("not", "Variant; D2LO's own DP agrees for n <= 700 and D2RB K24 for n <= 350. Pair formulas and the transfer theorem are paper-only (priority unverified).")),
    ("DA-43", "Opposite regime N <= 2k: r_k(N) = N (N<k), N-1 (k<=N<=2k-2), at N=2k-1 N-1 (k odd) or N-2 (k even), with maximizer counts; the earlier one-deletion rule (GA12) is false.", ("not", "Non-asymptotic regime, reproduced exhaustively by six readers (D2RB K17 up to k=50); GA12 (status fixed in FINDINGS) is false at N=2k-1 for even k and stays recorded as an error.")),
    ("DA-44", "Finite groups: largest 4-AP-free sets of order-64 groups (Heisenberg mod 4: 32; (Z/4)^3: 36; (Z/8)^2: 28; Z_2^2 x Z_16: 32), five-term Heisenberg mod 4: 48, H_5 in [42,44].", ("not", "Group variant; D2AS and D2PS reproduced 32, 36, 28 and 48 with MILP (solver results, no certificate). Import: computer-assisted.")),
    ("DA-45", "Klein-bottle Roth function (reflected midpoint, distinct terms) for N = 1..25.", ("not", "Unrelated variant; reproduced by D2GS and D2RF; no OEIS entry found on 2026-12-01.")),
    ("DA-46", "Small censuses: complement triples of maximum 3-AP-free sets to N=40, golden-ratio models, entropy tail, four-term saturation to N=20, two-site readout at N=7.", ("not", "Reproduced row for row by D2AS and D2PW. Side censuses.")),
    ("DA-47", "COMB-042: at step 40 the Cantor set is the unique maximizer of a quantum-walk return probability among the 20 maximum 3-AP-free subsets of [1,40].", ("not", "Variant numerics; only A262347(40) and r_3(40) were confirmed by D2LO.")),
    ("DA-48", "The 43-site witness in [3,211] (Ergezer) re-verified.", ("not", "Already in our report (r_3(211) = 43); D2LO re-verified the set.")),
    ("DA-49", "Construction level: rounding Behrend's dimension costs ln2 delta^2/(d*+delta) <= 0.1020148/sqrt(ln N) in log size, so dimension rounding creates no bounded log-periodic ripple.", ("not", "Refutes a Google-AI lead at the construction level only; identity and constants re-derived by D2GD, D2GS and D2RF (the inequality is asymptotic per D2GS). Says nothing about whether r_3 oscillates.")),
    ("DA-50", "Constructions: the Behrend sphere slice (d,m) = (11,14) first beats the base-3 set at N = 27^11 within the one-sphere family; the earlier 4.7e22 crossover was inflated.", ("not", "Reproduced by D2RB K14 and D2NE; the 4.7e22 figure is not in our report.")),
    ("DA-51", "Salem-Spencer counting function A(N)/N^(log_3 2) has limit-point set [1, 2^(log_3 2)], not two values.", ("not", "Already in our report (section 5) and ledger E142-C-0450; the delta brings the GLM files into agreement.")),
    ("DA-52", "Strjker block: exact mu and C = 2.2199269, weaker than 555tery's 2.219010.", ("not", "Already in our report (sections 3.2 and 4.4, C = 2.219927, grade Partly); D2RF reproduced GR92's exact rational.")),
    ("DA-53", "Literature: Sanders 2011's exponent of log log N is 6, the printed 5 being a calculation error (BOUND_ZOO B006R, FINDINGS GR04).", ("check", "05")),
    ("DA-54", "Literature: Bloom-Sisask's 5/41 is a remark inside the 1/9 note (arXiv:2309.02353), not an earlier announcement; the 1/9 note has no journal record.", ("check", "05")),
    ("DA-55", "Prior art: Raff-Zeilberger's table covers k=3 to D=17, k=4 to 8, k=5 to 5 (plus beta_6(1..4)); I_3 is OEIS A051013, cap_3(Z_n) A304884, numbers of maximum sets A262347; Theta(sqrt N) saturation is Csajbok-Nagy's.", ("check", "09")),
    ("DA-56", "Register correction rows B035R, B037R-B040R, B032R, B014N.", ("not", "They match our first-edition conflicts X-046, X-048, X-049 (resolved); the original rows stay uncorrected beside the R rows (D2RB).")),
    ("DA-57", "Our tag 'hexagon:2610.00151v1' collides with an unrelated arXiv id, and two links in our notes are dead (GR86, GR89).", ("check", "08")),
    ("DA-58", "Google-AI dump: 86 wrong and 8 misattributed claims out of 235.", ("not", "Documentary error catalogue; graded row by row by D2GS.")),
    ("DA-59", "Astra audits: MCode's finite-maximum density definition is trivial; Neon's LP omitted outside multipliers; our archived D=19 potential passes an independent all-edge replay; our exact_values.csv witnesses pass; Grok's 312 DRAT traces regenerated.", ("check", "10")),
    ("DA-60", "Packing: for fixed k and m, P_{k,m}(N)/r_k(N) -> m.", ("not", "Packing variant, not in our report; proof re-derived by D2AS; priority unverified.")),
    ("DA-61", "Growing k: iterated limits of r_k(N)/N are 0 with k outermost and 1 otherwise; a schedule k(N) = o(log N) has every value in [0,1] as a limit point; digit lower bound for prime p <= k.", ("not", "Growing-k regime, outside #142's fixed k; elementary parts verified by D2RF.")),
    ("DA-62", "Tooling: MCode's one-command verifier replays the six extended cutoffs.", ("not", "Tooling; other teams' code is not run.")),
    ("DA-63", "Documentary: MCode's audit of a third-party idea dump (MC14-MC22, MCC04-MCC12).", ("not", "D2MO confirmed eight of nine items and corrected MC19 (the certified wall is 211, not 212).")),
    ("DA-64", "Documentary: transcription of the Pollard-Codex Theorem 1 and appendix passages.", ("not", "D2MO matched Theorem 1 against the PDF text layer; the other eight passages are unchecked (no renderer).")),
    ("DA-65", "Formal build: openai/math cannot be checked out on Windows (dependency AINTLIB has an NTFS-forbidden path; G77).", ("not", "Confirmed by D2MO from the GitHub API tree.")),
    ("DA-66", "Neon: Lean and Rust results on 25 external transcript variants and a 12-error audit of that transcript.", ("not", "Variants unrelated to #142; D2NE's recomputed values agree.")),
]

PARTIAL = {
    "DA-55": "Raff-Zeilberger extents and OEIS prior art in check 09; the Csajbok-Nagy attribution in check 13.",
    "DA-59": "Only the two items about our artifacts (the D=19 potential and the exact_values.csv witnesses) are checked (check 10); the audits of MCode, Neon and Grok files are imported as reported.",
    "DA-07": "The cap_3 values used for the lower ends are recomputed in check 01; the rule and its priority are searched in check 09.",
    "DA-10": "Only the Lean fidelity and axioms are checked (check 07); the inequalities themselves are our C2 Theorem A.",
}

# ---------------------------------------------------------------------------
# 3. Checks, most important first.
# ---------------------------------------------------------------------------
LEAN_ENV = ("the trusted Lean environment (Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, "
            "formal-conjectures 72c0a4648ab62d881b1d133312509813a348d6fd; a read-only worktree of origin/main at "
            "ee93511 whose lean.exe and LEAN_PATH are recorded in ENV.txt beside the replay receipts in the session "
            "scratchpad; one Mathlib-importing lean.exe at a time under the machine-wide lock script kept there; "
            "compile with --root set to a new scratch folder, imported files first; never run lake build, update "
            "or cache there and never edit the worktree)")

CHECKS = [
    {
        "id": "01", "slug": "beta3-ladder-27-64", "importance": 5, "covers": ["DA-01", "DA-02", "DA-03", "DA-04", "DA-07"],
        "claim": ("Variant (bounded differences, three-term; not r_3(N)). Let f_{3,D}(n) be the largest number of ones in a 0/1 word of length n "
                  "with no ones at x, x+d, x+2d for any 1<=d<=D, and beta_3(D) = lim f_{3,D}(n)/n (it exists by subadditivity and is "
                  "non-increasing in D). Claimed: (i) 7 f_{3,27}(n) <= 2n+30 for all n, 30 least, and the period-28 residues "
                  "{0,1,3,4,9,10,12,13} avoid every step 1..27, so beta_3(27) = 2/7; (ii) 29 f_{3,28}(n) <= 8n+136 with a period-29 word, "
                  "so beta_3(28) = 8/29; (iii) 37 f_{3,29}(n) <= 10n+182 with a period-37 word legal through 36, so beta_3(D) = 10/37 for "
                  "29<=D<=36; (iv) 39 f_{3,37}(n) <= 10n+214 with a period-39 word legal through 38, so beta_3(D) = 10/39 for D = 37, 38; "
                  "(v) 13 f_{3,39}(n) <= 3n+85 and the period-52 residues {0,1,3,7,8,10,18,32,37,38,41,43} legal through 51 with a "
                  "triple at 52, so beta_3(D) = 3/13 for 39<=D<=51; (vi) 48 f_{3,52}(n) <= 11n+317 and period-65 words of weight 14 legal "
                  "through 64, so 14/65 <= beta_3(D) <= 11/48 for 52<=D<=64 and the 3/13 plateau ends at 51. Claimed counts: 79,685 "
                  "strictly-positive-prefix legal words at D=27 including the empty word (none of length 63); 285,079 at D=28; "
                  "2,978,198 at D=37; the D=39 frontier empty at length 243; 16,132,384 histories at D=52. A 41-site word with 16 ones "
                  "attains the constants in (i), (ii) and (v). The Grok seat's replay of beta_3(D) for D<=38 is the same claim."),
        "sources": ("At CUT ee93511a59: lab/astra_cyclic27/README.md and strict_prefix.json; lab/astra_prefix_density/README.md; "
                    "lab/astra_prefix_crosscheck/README.md, cutoff39.md, cutoff39.tsv, layers39.tsv, cutoff52-lower.md, receipt.tsv; "
                    "lab/atlas_review_20261130/words-28-8-29.json, cutoff52-witness.json, StrictPrefix28.lean; "
                    "neon4-dossier/tsotchke-bridge/results/beta3_D52_strict_drop.txt; neon4-dossier/CLAIMS.md C34, C37; "
                    "grok-dossier/beta_ladder/ladder.json, README.md; BOUND_ZOO.csv ASB10-ASB14, NW6B1 and RVB01 (stale 3/13 upper end); "
                    "FINDINGS.tsv AS19, AX06, AX10, AX11, AX17, GA21, AML2, NW6F1, RV05, GR124; CLAIMS.md (same ids); "
                    "papers/suite/E142-P1-Main-White-Paper.md Thm 5.6, Table 1, Lemma 5.2; papers/suite/FRONTIER-ADDENDUM.md; "
                    "MEGA_REPORT.md s3.1; white-paper/ERDOS_142_ATLAS.md App K, P, Q, T; papers/local-density s3, s8; README.md; "
                    "AGENTS.md (frontier block); docs/research/SCIENTIFIC_REVIEW.md; lab/BETA_DECAY.md. Reader notes: X2_astra A1-A3; "
                    "X2_grok-dossier A1; X2_papers-suite A1; X2_papers-white A1, A4; X2_release-compliance A1; X2_registers-findings A1-A3; "
                    "X2_registers-bounds-atlas D2RB-A03; X2_lab-other A1; X2_neon D2NE-A-2. Our dossier: report section 3.7 (title "
                    "'exact through D = 26', the D=27 cell, the 1 December update paragraph); registers E142-G-1011, G-1312, G-1318, "
                    "G-1327, G-0374, G-1192, G-1260, G-1287, G-0628, E142-X-536, X-517."),
        "method": ("Independent exact recomputation with our own pinned code, by two separately written routes, plus a line-by-line proof check. "
                   "(1) Route A: rerun erdos142-opus-computation/delta_d2rb/run_checks.py checks K01-K07 and K07U unchanged (record its SHA-256, "
                   "command and interpreter), asserting every constant and count above. (2) Route B: compile "
                   "<NOTES>/reconciled/tools/D2AS_prefix_verifier.cpp (jump-history label closure, written separately) and run "
                   "(k,D,p,q) = (3,27,2,7), (3,28,8,29), (3,29,10,37), (3,37,10,39), (3,39,3,13), (3,52,11,48), asserting the maximum labels "
                   "30, 136, 182, 214, 85, 317; for D=39 also run <NOTES>/reconciled/tools/d2pw_checks/run_d39.py (length layers). (3) Lower "
                   "ends: our cyclic search <NOTES>/reconciled/tools/d2pw_checks/cyc_cap.py for P = 28, 29, 37, 39, 52, 65, and a direct legality check of every "
                   "quoted witness (both period-65 sets) through its stated step, with a forbidden triple at the next step. (4) Negative "
                   "controls: slope 2/7 at D=26 and slope 5/18 at D=27 must not close; a witness with one inserted triple must be rejected. "
                   "(5) Line-by-line check of the reduction lemma (cut after the last minimum of the prefix score; the suffix has strictly "
                   "positive prefixes; deleting a prefix keeps legality) as written in lab/astra_cyclic27/README.md, "
                   "lab/cutoff22-future/README.md and P1 Lemma 5.2, and of the monotonicity step that spreads each rung over its plateau. "
                   "(6) Run nothing under lab/, grok-dossier/ or neon4-dossier/. Label if all pass: numerical, exact, exhaustive over the "
                   "strictly-positive-prefix words (own code, unreviewed); every route shares the lemma, so record the correlated "
                   "verification (E142-G-0756)."),
        "refuter": ("A 0/1 word legal for every step <= D whose score exceeds the claimed constant (for example 7(ones) - 2(length) = 31 at D=27, "
                    "or 48(ones) - 11(length) > 317 at D=52); a closure that fails to terminate, ends with a larger label or gives different "
                    "word or history counts; a quoted periodic word with a three-term progression at or below its stated step, or none at "
                    "the next step; a cyclic set legal through D with density above the claimed value; a gap in the reduction lemma. Any "
                    "of these keeps the report cell 'unchecked' and opens a conflict row."),
        "budget": ("CPU <= 25 min, RAM <= 4 GB (the D=39 and D=52 closures dominate; run them alone, one at a time); if a run reaches the "
                   "cap, stop it and record 'not reproduced at this budget'; never above 8 GB."),
        "changes": ("Report section 3.7: title, table (exact rungs 27-51, window [14/65, 11/48] for 52-64) and text; closes E142-G-1011, "
                    "G-1312, G-1318, G-1327, G-0374, G-1192; resolves E142-X-536; G-1260 and G-1287 partly; X-517 stays moving-target at 52."),
    },
    {
        "id": "02", "slug": "lean-bridgeA-A3-and-noPowerLaw", "importance": 5, "covers": ["DA-25", "DA-26"],
        "claim": ("Two sorry steps in our Lean drafts are closed by the Grok seat's proofs. (i) GrokFV.exists_free_not_summable has exactly the "
                  "type of our FV142A.exists_free_not_summable: for k >= 3, if the series over m of maxCard k (2^m)/2^m diverges, some A in N "
                  "with IsAPOfLengthFree A k has a divergent reciprocal sum (step A3, block gluing along every third dyadic scale); with it "
                  "GrokFV.variants_lower_of_erdos3 has the type of FV142A.variants_lower_of_erdos3 (formal-conjectures' erdos_3 statement "
                  "implies variants.lower, r_k(N) = o(N/log N), for every k > 1), so bridge (a) holds without sorryAx. (ii) "
                  "GrokFV.three_noPowerLaw : FV142V.NoPowerLaw 3, i.e. for every c > 0 and real alpha, r_3 is not asymptotic to c N^alpha, "
                  "via rothNumberNat N <= r_3(N) <= rothNumberNat (N+1) and Mathlib's Roth and Behrend theorems. Claimed axioms: propext, "
                  "Classical.choice, Quot.sound only. These are formal checks of known mathematics (a statement bridge), not progress on #142."),
        "sources": ("grok-dossier/lean-ci/proofs/GrokFV142A3.lean, GrokFV142Variants.lean, HANDOFF.md; grok-dossier/lean-ci/run_all.sh, "
                    "expect.sh, README.md; FINDINGS.tsv GR204; seats/grok-tsotchke-findings.tsv GR204; CI run 46709847934 (log read by the "
                    "D2GD reader); our erdos142-opus-computation/lean_drafts/FV142BridgeA.lean (A3 sorry), FV142Variants.lean "
                    "(three_noPowerLaw sorry), FV142BridgeB.lean; the replay receipts in the session scratchpad (lean_ci_replay/work: "
                    "results.txt, GrokFV142A3.log, GrokFV142Variants.log, FV142BridgeA.log, FV142Variants.log, SOURCES.sha256); reader notes "
                    "X2_grok-dossier A2 and X2_grok-seat-tsotchke-google D2GS-A09; ledger E142-C-0614; report section 9.1 (rows "
                    "FV142BridgeA 'kernel-checked here modulo A3' and FV142Variants 'statements only for the rest'); note 25 sections 4a-5; "
                    "note 32 row LBF-1."),
        "method": ("Reading the Lean statements and elaborating them in " + LEAN_ENV + ". (1) Confirm that the SHA-256 of each source at CUT and "
                   "of our working-tree drafts equals the receipts' SOURCES.sha256 (the triage pre-check P2 in reconciled/DV_plan.md section 6 did this; repeat it before "
                   "running). (2) In a new scratch folder compile FV142BridgeB, FV142BridgeA, FV142Variants, GrokFV142A3 and GrokFV142Variants "
                   "in dependency order. (3) Compile a check file importing GrokFV142A3 and GrokFV142Variants that states "
                   "'theorem dv_A3 : type_of% @FV142A.exists_free_not_summable := @GrokFV.exists_free_not_summable', the same for "
                   "variants_lower_of_erdos3 and for FV142V.three_noPowerLaw, then '#print axioms' for the three; paste the exact output. "
                   "(4) Optional: splice the Grok proof bodies into scratch copies of our two drafts and confirm that '#print axioms "
                   "FV142A.variants_lower_of_erdos3' no longer lists sorryAx. (5) Read the definitions the statements use (dyadic, Erdos3At, "
                   "Erdos3Statement, NoPowerLaw, r, maxCard) against note 25. (6) Forbidden-token grep (sorry, admit, axiom, native_decide, "
                   "implemented_by, unsafe) over the two Grok files. Label if all pass: kernel-checked (third-party proof of our statement)."),
        "refuter": ("A type mismatch in any of the three type_of% checks; sorryAx or any axiom beyond propext, Classical.choice, Quot.sound in "
                    "the printed output; a source hash that differs from the receipts (rebuild and decide again); a forbidden token in the "
                    "Grok files; a definition in our drafts changed after the receipts were made."),
        "budget": ("CPU <= 15 min, RAM <= 4 GB (in the receipts' progress log no file took longer than {MAX_SECONDS} s); one scratch "
                   "session shared with checks 06 and 07."),
        "changes": ("Report section 9.1 rows for FV142BridgeA and FV142Variants; ledger E142-C-0614 (verify status) and the A3 paragraph; "
                    "E142-C-1634 relaxed; a follow-up for the merge: import the Grok lemma into our drafts (note 32 LBF-1)."),
    },
    {
        "id": "03", "slug": "beta4-ladder-9-26", "importance": 4, "covers": ["DA-15", "DA-16", "DA-17", "DA-18"],
        "claim": ("Variant (bounded differences, four-term; not r_4(N)). With f_{4,D}(n) and beta_4(D) defined as for k=3 but forbidding four "
                  "ones at x, x+d, x+2d, x+3d (1<=d<=D): beta_4(D) = 6/11 for 7<=D<=10 (11 f_{4,7}(n) <= 6n+28; period-11 words legal "
                  "through 10; D = 9, 10 lie beyond Raff-Zeilberger's printed D<=8); beta_4(11) = 27/56 (56 f <= 27n+215; a period-56 word "
                  "with 27 ones whose first 4-AP has step 12); beta_4(12) = beta_4(13) = 33/70 (70 f_{4,12} <= 33n+278; a period-140 word "
                  "with 66 ones, first 4-AP at step 14); beta_4(D) = 8/17 for 14<=D<=16 (17 f <= 8n+68); 5/11 for 17<=D<=21 "
                  "(11 f <= 5n+50; a period-22 word); beta_4(22) = 16/39 (39 f_{4,22}(n) <= 16n+236 for every n, 236 sharp through a "
                  "20-site 4-AP-free subset of [1,34]; a period-78 word with 32 ones legal through 22, with a forbidden progression at 23); "
                  "beta_4(D) = 11/27 for 23<=D<=26 (27 f_{4,D}(n) <= 11n+166, sharp; period-27 word 111011011100000101010000000 legal "
                  "through 26); beta_4(27) open. Deposited certificates: lab/cutoff22-future/cutoff22.ap4.xz (claimed 1,130,075 rows, "
                  "811,806,470 checker visits, 1,654,840 leaf look-ups) and lab/cutoff23-26/cutoff23.ap4.xz to cutoff26.ap4.xz (counts "
                  "as tabulated in lab/cutoff23-26/README.md)."),
        "sources": ("lab/cutoff22-future/README.md, cutoff22.ap4.xz, timings.json, LEAN-REPLAY.md, BlockInduction.lean; "
                    "lab/cutoff22-lower/README.md (Period78.lean); lab/cutoff23-26/README.md, certificates.json, cutoff23.ap4.xz, "
                    "cutoff24.ap4.xz, cutoff25.ap4.xz, cutoff26.ap4.xz; lab/cutoff22-23-55/README.md (superseded 23/55); "
                    "lean/CertificateGap.lean, lean/Cutoff23Plateau.lean, lean/Cutoff22Induction.lean; neon4-dossier/CLAIMS.md C38, C39; "
                    "neon4-dossier/tsotchke-bridge/results/beta4_D11_22_exact_cert.txt and beta4_D11_24_ladder.csv (the CSV contradicts "
                    "C38/C39); grok-dossier/beta_ladder/k_ladder.json, K_LADDER.md; BOUND_ZOO.csv AST422, AST423B, NW6B2, AC422B; "
                    "FINDINGS.tsv AST422X, AC422V, AST423P, GR125, GR205, GR210, NE17; papers/suite P1 Table 2 and FRONTIER-ADDENDUM.md; "
                    "white-paper/ERDOS_142_ATLAS.md App P, Q, U; README.md; AGENTS.md. Reader notes: X2_papers-suite A2; X2_papers-white A2; "
                    "X2_release-compliance A2; X2_registers-findings A4, A5; X2_registers-bounds-atlas D2RB-A01, A02, A04; X2_lab-other A2; "
                    "X2_neon D2NE-A-1; X2_grok-dossier A1. Our dossier: report section 3.7 (k=4 given only to D=8); registers E142-G-1320, "
                    "G-1361."),
        "method": ("Independent check of their certificate data with our own checkers, plus an independent exact recomputation. (1) Extract "
                   "read-only copies of the five .ap4.xz files from CUT and run our two separately written readers, "
                   "erdos142-opus-computation/delta_d2rb/ap4_cert_check.cpp and erdos142-opus-computation/delta_d2lo/ap4block_check.cpp; "
                   "assert acceptance, maximum 236 at D=22 and 166 at D=23..26, and the published row, visit and leaf counts. (2) Our own "
                   "all-word enumeration (strict-positive-prefix or dominance, not their checker) for (k,D,slope) = (4,22,16/39) and "
                   "(4,23,11/27), asserting maximum scores 236 and 166; rerun run_checks.py K09, K19, K21-K23 and K30 for the left endpoints "
                   "D = 7, 11, 12, 14, 17 (maxima 28, 215, 278, 68, 50) and the witnesses. (3) Legality of the period-11, 56, 140, 17, 22, "
                   "78 and 27 words through the stated step and failure at the next; sharpness from a 20-site 4-AP-free subset of [1,34] "
                   "(r_4(34) = 20, OEIS A003003). (4) Note that 24..26 follow from 23 by monotonicity. Run nothing under lab/ or "
                   "neon4-dossier/. Label if all pass: certificate-checked by our own readers for 22..26 (unreviewed); numerical, exact for "
                   "the left endpoints."),
        "refuter": ("Either reader rejects a certificate or reports different counts; a legal word with 39(ones) - 16(length) > 236 at D=22 or "
                    "27(ones) - 11(length) > 166 at D=23; a witness with a forbidden four-term progression below its stated step (or none at "
                    "the next step); no 20-site 4-AP-free subset of [1,34]."),
        "budget": "CPU <= 20 min, RAM <= 3 GB (each certificate replay took well under a minute for our readers); never above 8 GB.",
        "changes": ("Report section 3.7, k=4 sentence (exact through D=26, beta_4(27) open); closes E142-G-1320 and the k=4 part of "
                    "E142-G-1361."),
    },
    {
        "id": "04", "slug": "beta5-ladder-7-26", "importance": 4, "covers": ["DA-21", "DA-22"],
        "claim": ("Variant (bounded differences, five-term; not r_5(N)). beta_5(D) = 16/25 for 7<=D<=24: 25 f_{5,7}(n) <= 16n+96 for every n "
                  "(96 sharp at n = 19 through [1,19] minus {5,10,15}), and the period-25 word 1110110101111011110001001 (16 ones) has no "
                  "five-term progression of step 1..24 and has one at step 25. For D = 25, 26: 5/9 <= beta_5(D) <= 5/8, from "
                  "8 f_{5,25}(n) <= 5n+42 (sharp at n = 94, where r_5(94) = 64; 1,017,956 strictly-positive-prefix words including the "
                  "empty word, first empty level 103) and a period-27 word with 15 ones legal through 26. Prior art as claimed: "
                  "Halbeisen and Halbeisen (2005) published the cyclic capacities 16 at period 25 and 15 at period 27; the interval bounds "
                  "and constants are the new part (priority unverified)."),
        "sources": ("lab/atlas_review_20261130/k5-cutoff7.md, k5-cutoff25.md, verify_k5_cutoff7.py, verify_k5_cutoff25.py, "
                    "verify_k5_cutoff25.cpp, FiveTermCutoffs.lean; neon4-dossier/tsotchke-bridge/results/beta5_D7_10_and_k4d22.txt "
                    "(historical [1/2, 9/14]); BOUND_ZOO.csv K5B7, K5B25; FINDINGS.tsv K5F7; papers/suite/FRONTIER-ADDENDUM.md and P1 "
                    "Table 2; white-paper/ERDOS_142_ATLAS.md App Q, U (citing the 2005 paper, pp. 118-119, at ems.press serial article "
                    "45272); README.md. Reader notes: X2_papers-suite A3; X2_papers-white A3; X2_release-compliance A3; X2_lab-other A3; "
                    "X2_registers-bounds-atlas D2RB-A04; X2_registers-findings A5. Our dossier: report section 3.7 (k=5 to D=6, "
                    "beta_5(6) = 11/17, E142-C-1718); register E142-G-1361 (beta_5(7) open in Neon files)."),
        "method": ("Independent exact recomputation with our own pinned code, plus a literature read. Rerun run_checks.py K08a, K08b (and K10 "
                   "as a regression for 11/17); run erdos142-opus-computation/delta_d2lo/d2lo_prefix_enum.py at (5,25,5/8) and "
                   "d2lo_prefix_merged.py at (5,7,16/25); assert the constants 96 and 42, the word count and the first empty level; check "
                   "legality of the period-25 and period-27 words and the 19-site set; take r_5(94) = 64 from the OEIS A003004 b-file "
                   "(record URL, date, hash). Read the 2005 paper's cited pages and record exactly what it proves (cyclic capacities only, "
                   "or interval bounds too). Label if all pass: numerical, exact (own code, unreviewed)."),
        "refuter": ("A word legal for steps <= 7 with 25(ones) - 16(length) > 96; at (5,25) a strictly-positive-prefix legal word of length "
                    ">= 103 or a score above 42; a five-term progression in a witness below its stated step; the 2005 paper already "
                    "containing the interval bounds (then the priority wording changes)."),
        "budget": "CPU <= 10 min, RAM <= 2 GB; literature read <= 15 min.",
        "changes": "Report section 3.7, k=5 sentence (16/25 on 7..24, [5/9, 5/8] at 25 and 26, prior-art sentence); E142-G-1361 (k=5 part).",
    },
    {
        "id": "05", "slug": "k3-upper-history-primary-sources", "importance": 4, "covers": ["DA-53", "DA-54"],
        "claim": ("Three corrections to the history of k=3 upper bounds in our report. (a) Sanders 2011: arXiv:1011.0104v3 Theorem 1.1 prints "
                  "r_3(N) << N (log log N)^5/log N; Bloom (arXiv:1405.5800, J. London Math. Soc. 2016) and Kelley-Meka's introduction say "
                  "the 5 is a calculation error and the method gives 6 (FINDINGS GR04, BOUND_ZOO B006R); our readers disagree on what to "
                  "record (D2PS-X-001 'source-dependent', favouring 5 for the arXiv text; D2RB-X-001 'resolved', 6 corrected); our report "
                  "states 6 with the note that the Annals text was not re-read (E142-X-405). (b) Bloom-Sisask's 5/41 is not a separate "
                  "announcement: arXiv:2309.02353v1 itself (introduction and the remark after Lemma 6) says a more elaborate version of the "
                  "argument gives 5/41, not written out (GR188; our report rows 'announced ... never written up'; gap E142-G-1084). "
                  "(c) Bloom-Sisask's 1/9 note has one arXiv version and no journal record (GR187, E26), while BOUND_ZOO B003 labels it "
                  "'verified'."),
        "sources": ("FINDINGS.tsv GR04, GR187, GR188; BOUND_ZOO.csv B003, B006, B006R; papers/suite/ERRATA-v0.4.0.md (erratum L-8, E26); "
                    "ATLAS.md section 4.1 and the 5/41 line; reconciled/D2PS_conflicts.csv D2PS-X-001 and reconciled/D2RB_conflicts.csv "
                    "D2RB-X-001; X2_papers-suite section 7 item 1; X2_registers-bounds-atlas D2RB-G-013; our report section 3.1 (Sanders "
                    "row and the 5/41 row), section 6 (ratio table row 5/41) and the sources table (Sanders 2011); registers E142-X-405, "
                    "E142-G-0040, E142-G-1084, E142-G-0041, G-0072, G-0272. Primary: arXiv:1011.0104v3; Ann. of Math. 174 (2011) 619-636 "
                    "(resolve its DOI through Crossref); arXiv:1405.5800; arXiv:2302.05537; arXiv:2309.02353v1; Crossref."),
        "method": ("Literature check: read and quote-check the primary sources. Read Theorem 1.1 of arXiv v3 and, if reachable, the published "
                   "Annals text (publisher page or a posted published version); read Bloom 2016's section 1 history table and its remark on "
                   "the exponent; read Kelley-Meka's introduction; read arXiv:2309.02353v1's introduction and the remark after Lemma 6; "
                   "query the arXiv API (versions, journal_ref) and Crossref for 2309.02353. Record fetch status and support separately "
                   "and keep at most one short quote. If the Annals text cannot be reached, record 'Unverified (today)' and keep "
                   "E142-X-405 as it is. Do not fetch erdosproblems.com; no personal data in queries."),
        "refuter": ("(a) The published Annals text prints exponent 6 (then 'the paper prints 5' must name arXiv v3 only), or Bloom 2016 does "
                    "not call the 5 an error (then our resolution to 6 fails); (b) no 5/41 sentence in 2309.02353, or an earlier separate "
                    "announcement exists; (c) a journal version or journal reference for 2309.02353 exists."),
        "budget": "Wall <= 30 min; network only, negligible CPU.",
        "changes": ("Report section 3.1 (Sanders and 5/41 rows), section 6 (5/41 row), sources table; E142-X-405 note; E142-G-1084 closed "
                    "or kept; the two reader conflicts D2PS-X-001 and D2RB-X-001 settled."),
    },
    {
        "id": "06", "slug": "lean-rothNumberNat-bridge", "importance": 4, "covers": ["DA-27"],
        "claim": ("Formal bridge for k=3 only: for every N, including 0, formal-conjectures' three-term extremal function on [1,N] equals "
                  "Mathlib's rothNumberNat N (largest 3-AP-free subset of {0,...,N-1}): HistoricalFindings.maxCard_three_eq_rothNumberNat "
                  "(N : Nat) : Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N, with axioms propext, Classical.choice, Quot.sound. "
                  "This would turn our derived fact E142-C-0594 into a kernel-checked one and close E142-G-1046; the k-general bridge "
                  "of E142-G-1013 is a separate matter."),
        "sources": ("docs/research/HistoricalFindings.lean; docs/research/HISTORICAL_REPLAY.md; lab/sparse_formal/FormulaAudit.lean "
                    "(imported); grok-dossier/lean-ci/proofs/GrokFV142Variants.lean (le_extremalNumber_three, threeAPFree_of_apFree); "
                    "erdos142-opus-computation/lean_drafts/FV142BridgeB.lean (maxCard_eq_extremalNumber); white-paper/ERDOS_142_ATLAS.md "
                    "App D, U; CHANGELOG.md (Unreleased); reader notes X2_papers-white A6, X2_release-compliance A4, X2_lab-other A4; "
                    "receipts (HistoricalFindings.log); ledger E142-C-0594; gaps E142-G-1046, E142-G-1013; note 25; report section 9."),
        "method": ("Reading the Lean statement and elaborating it in " + LEAN_ENV + ". In the session of check 02 compile FormulaAudit and "
                   "HistoricalFindings in dependency order and a check file with '#check @HistoricalFindings.maxCard_three_eq_rothNumberNat', "
                   "'#print axioms' and 'example : forall N, Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N := "
                   "HistoricalFindings.maxCard_three_eq_rothNumberNat'. Fidelity: open FormalConjectures/ErdosProblems/142.lean at the "
                   "pinned formal-conjectures commit inside the worktree's package folder (read only) and confirm that erdos_142 uses "
                   "Set.IsAPOfLengthFree.maxCard with the same arguments; compare with the d0fda09 version quoted in note 25; read "
                   "Mathlib's rothNumberNat definition at 0df444a. Label if all pass: kernel-checked (third-party proof)."),
        "refuter": ("An elaboration error, a non-standard axiom, a source hash that differs from the receipt, or 142.lean at the pin using a "
                    "different extremal function or ground set than Set.IsAPOfLengthFree.maxCard."),
        "budget": "CPU <= 10 min, RAM <= 4 GB (shared Lean session).",
        "changes": ("Ledger E142-C-0594 (derived -> kernel-checked); closes E142-G-1046; E142-G-1013 partly; the FV142Variants docstring "
                    "that says the bridge 'is not written' and report section 9."),
    },
    {
        "id": "07", "slug": "lean-dossier-derived-theorems", "importance": 4, "covers": ["DA-28", "DA-31", "DA-10"],
        "claim": ("Kernel-level checks, in the Grok seat's Lean files, of theorems our dossier derived on paper. (a) GrokStmt.cor5_9_pointwise: "
                  "for every N >= 1 some j in [3,64] minimizes r_j(N)/r_{j+1}(N) over 3..64, and that minimum is at most "
                  "(r_3(N)/r_65(N))^(1/62) (unconditional; our E142-C-0790, first clause). (b) GrokStmt.fixed_index_4096_from_estimates: "
                  "assuming, eventually in N, r_3(N) <= N exp(-c (log N)^(1/12)) with c > 0 and N exp(-C (log N)^(1/13)) <= r_4097(N), some "
                  "j in [3,4096] has liminf_N r_j/r_{j+1} = 0 and the set of N with r_j/r_{j+1} <= exp(-(c/(2*4094)) (log N)^(1/12)) has "
                  "upper density >= 1/4094 (our E142-C-0789 and E142-C-0574, conditional on the two estimates, which are Kelley-Meka's "
                  "refereed bound and O'Bryant's lower bound with exponent 1/ceil(log2 4097)). (c) GrokStmt.sandwich_upper and "
                  "GrokSandwichLower (sandwich_lower, thm5_3): max over n of r_3(n)/(n+D) <= beta_3(D) <= min over m <= 2D+1 of r_3(m)/m "
                  "(our C2 Theorem A). (d) GrokThm55.thm5_5 (no power law for beta_3(D); covers only log beta/log D -> 0 per D2GD). "
                  "These are statements on the ratio question and on the bounded-difference variant, not on #142's asymptotic formula."),
        "sources": ("grok-dossier/lean-ci/proofs/GrokStatements.lean, GrokCor59.lean, GrokFixedIndex.lean, GrokSandwichLower.lean, "
                    "GrokThm55.lean; grok-dossier/R3_RJ_REMARK.md; grok-dossier/WHITE_PAPER_edition2.1.md Thm 5.3-5.5, Prop 5.8, Cor 5.9; "
                    "papers/suite P1 Prop 5.8, Cor 5.9; lab/fixed_index_density/README.md; lab/RATIO_NOTE.md; "
                    "neon4-dossier/notes/RATIO_SEPARATION_NOTE.md; FINDINGS.tsv GR128, AX09, ASTRATIO, AC59Q; BOUND_ZOO.csv B028; "
                    "white-paper/ERDOS_142_ATLAS.md App L; receipts (GrokCor59.log, GrokFixedIndex.log, GrokStatements.log; no axiom "
                    "output exists for GrokSandwichLower and GrokThm55). Reader notes: X2_grok-dossier A3, A5; X2_papers-suite A5, A8; "
                    "X2_papers-white A5; X2_release-compliance A9; X2_registers-findings A9; X2_registers-bounds-atlas D2RB-A06; "
                    "X2_lab-other A5; X2_neon D2NE-A-7; X2_grok-seat-tsotchke-google D2GS-A07. Our dossier: report section 6 (uniform and "
                    "density forms) and section 3.7 (sandwich); ledger E142-C-0574, C-0783, C-0789, C-0790, C-1634; conflict E142-X-459; "
                    "note 23."),
        "method": ("Reading the Lean statements, elaborating them in " + LEAN_ENV + ", and a line-by-line proof check. (1) In the shared "
                   "session compile GrokStatements, GrokCor59, GrokSandwichLower, GrokFixedIndex, GrokThm55 and a check file printing "
                   "axioms for cor5_9_pointwise, fixed_index_4096_from_estimates, sandwich_upper, sandwich_lower, thm5_3 and thm5_5 (the "
                   "last three have no printed axioms in the receipts). (2) Fidelity: read the definitions f, beta, BDFree, maxCard, "
                   "goodLengthCount and the Stmt_* propositions; compare each conclusion with our ledger rows; check that the hypotheses are "
                   "no stronger than the published estimates (exponent 1/12 in Kelley-Meka FOCS 2023 and the Bloom-Sisask exposition, "
                   "Essential Number Theory 2 (2023); exponent 1/ceil(log2 k) in O'Bryant, Electron. J. Combin. 18 (2011), "
                   "doi:10.37236/546, at k = 4097; the log base is immaterial); confirm that every liminf and limsup is of a sequence "
                   "proved bounded in [0,1], so Mathlib's junk values cannot make a conclusion vacuous. (3) Line-by-line check of the "
                   "pigeonhole step and the finite subadditivity of upper density. Report the conditional status explicitly. Label if all "
                   "pass: kernel-checked (conditional where stated), third-party Lean."),
        "refuter": ("A hypothesis stronger than the literature (a vacuous conditional); a conclusion weaker than the ledger statement while the "
                    "report claims equality; a definition of beta that differs from the report's (ground set or limit form); a non-standard "
                    "axiom; a liminf or limsup of a sequence not shown bounded."),
        "budget": "CPU <= 15 min, RAM <= 4 GB (shared Lean session); reading <= 30 min.",
        "changes": ("Ledger E142-C-1634 (no dossier-derived theorem had a kernel check) relaxed; qualifiers of E142-C-0789, C-0790, C-0574; "
                    "report sections 6 and 3.7 gain a third-party kernel check, conditional for the fixed index."),
    },
    {
        "id": "08", "slug": "own-tag-and-dead-links", "importance": 4, "covers": ["DA-57"],
        "claim": ("Defects in our first edition found by the Grok seat. (a) Our tag 'hexagon:2610.00151v1' (for Naslund's 0.7580758 "
                  "square-difference exponent, copied from Tao's optimizationproblems constants page 4b) parses as an arXiv id, and arXiv "
                  "2610.00151 is an unrelated paper ('Intrusion Detection for Agentic Processes'). (b) Two links in our notes are dead: "
                  "old.renyi.hu/~szemered/pub.html and the www2.math.ethz.ch EJC mirror v13i1r99.pdf."),
        "sources": ("FINDINGS.tsv GR86, GR89; seats/grok-audit.md; our files listed in the triage pre-check P5 of reconciled/DV_plan.md (note 06, note 07, note 12, "
                    "93_CLAIMS.md, 93_claims_ledger.csv row E142-C-0309, V_analogues.md, reconciled/AC_claims.csv, "
                    "reconciled/tools/finalize_verifier_fixes.py); reader notes X2_registers-findings A10, X2_lab-other section 5, "
                    "X2_grok-seat-tsotchke-google check C11; teorth/optimizationproblems constants/4b.md (GitHub raw, pin a commit)."),
        "method": ("Literature check plus a grep of our own files. Query the arXiv API for 2610.00151 (title, category, versions); fetch "
                   "teorth/optimizationproblems constants/4b.md at a pinned commit and read how the Naslund entry is cited (what 'hexagon' "
                   "denotes and the correct identifier or URL); record today's HTTP status of the two links and find the canonical "
                   "replacement (for example the EJC article page of v13i1r99); confirm the occurrence list of the pre-check; propose the "
                   "corrected tag and links for the merge (no edits in this check)."),
        "refuter": ("arXiv 2610.00151 is in fact the Naslund paper, or 'hexagon:' is a documented identifier scheme whose resolver gives the "
                    "cited paper (then the tag is a faithful copy and the fix is to add the resolver); either link returns the cited "
                    "content."),
        "budget": "Wall <= 15 min; negligible CPU.",
        "changes": ("Note 06, ledger E142-C-0309 and every copy listed in the pre-check; notes 07 and 12; the D2GS and D2LO gap rows about "
                    "GR86 and GR89 closed after the merge."),
    },
    {
        "id": "09", "slug": "bounded-difference-priority-search", "importance": 4, "covers": ["DA-07", "DA-55"],
        "claim": ("Priority and novelty of the bounded-difference values. Claimed by the lanes: the values beyond Raff-Zeilberger's printed "
                  "table (k=3, D>=18; k=4, D>=9; k=5, D>=6) and their sharp constants are new ('priority unverified' in most files; "
                  "'world record' or 'new' in Neon C34, C37-C39 and parts of the papers); Raff-Zeilberger print k=3 to D=17, k=4 to D=8, "
                  "k=5 to D=5 (our E142-C-1183); the observed rule beta_3(D) = max over P > D of cap_3(Z_P)/P (cap_3 = OEIS A304884) "
                  "holds for 13<=D<=51 and fails at D=12; Halbeisen and Halbeisen (2005) already have the cyclic capacities used for k=5."),
        "sources": ("papers/suite/E142-P1-Main-White-Paper.md Q2, Prop 5.7; FINDINGS.tsv GR119, GR124, ARZTAB, NOV01; scripts/novelty_gate.py "
                    "and docs/NOVELTY_GATE.md; white-paper/ERDOS_142_ATLAS.md App Q, U; README.md; neon4-dossier/CLAIMS.md C34, C37-C39; "
                    "lab/astra_cyclic27/README.md and lab/astra_prefix_crosscheck/cutoff39.md ('priority unverified'); reconciled/D2PS_nulls.csv, "
                    "D2RF_nulls.csv, D2AS_nulls.csv (the readers' null searches); our ledger E142-C-1183; our report section 3.7 ('new to our "
                    "knowledge' for beta_5(6)); arXiv:0907.2831v2 and the authors' online supplement (Rutgers 'szemeredi' page); OEIS "
                    "A304884, A003002-A003004; the 2005 Halbeisen paper (ems.press serial article 45272)."),
        "method": ("Literature and novelty search, logged with dates and tools (assume each value is known until a search fails to find it). "
                   "(1) Re-read the Raff-Zeilberger table in arXiv:0907.2831v2 (the page-2 image if the text layer lacks it) and the "
                   "authors' online supplement, to fix the printed ranges and see whether the supplement goes further. (2) Search arXiv "
                   "(full text where possible, for example alphaXiv), zbMATH Open, OEIS (the ladder values as fractions and as numerator "
                   "and denominator sequences; the comments of A304884 for a max-over-P rule), the web for theses and MathOverflow, with "
                   "terms such as 'bounded common difference', 'Raff Zeilberger', 'arithmetic progressions with bounded differences', "
                   "'cyclic Roth number'. (3) Read the 2005 paper's cited pages. (4) Record each null with query, date and tool; claim no "
                   "priority (00 section (a))."),
        "refuter": ("A published or posted table (paper, thesis, OEIS entry, the Raff-Zeilberger supplement) with any of beta_3(18..51), "
                    "beta_4(9..26), beta_5(6..24) or the constants, or a stated max-over-P characterization; the corresponding rows then "
                    "become 'known' with the citation."),
        "budget": ("Wall <= 40 min; negligible CPU; record tool failures (several readers found Firecrawl credits exhausted; use the arXiv "
                   "API, alphaXiv, Tavily, Parallel or WebFetch)."),
        "changes": ("Priority wording for every new rung in report section 3.7 and in the merged ledger rows; null-search register rows; "
                    "E142-G-1407 and D2RB-G-008."),
    },
    {
        "id": "10", "slug": "outside-replay-of-our-plateau-certificate", "importance": 3, "covers": ["DA-59"],
        "claim": ("The Astra audit (seats/astra-claim-review.md, CE1) replayed our archived D=19 plateau potential: it decompressed "
                  "erdos142-opus-computation/plateau_d19/out/run1/h_D19_p8_q27.u8.gz, rebuilt the 38-bit window graph with a separate "
                  "enumerator (lab/neon_plateau_replay/audit.cpp) and found no negative-slack edge among 19,925,242, with max h = 104 and "
                  "a failing negative control; CE2 checked every nonempty witness in our erdos142-opus-computation/results/exact_values.csv. "
                  "This is the outside replay our note 27 asked for (variant: bounded differences)."),
        "sources": ("seats/astra-claim-review.md (CE1, CE2); seats/astra-closure.md; lab/neon_plateau_replay/audit.cpp and README.md; "
                    "erdos142-opus-computation/plateau_d19/README.md, MANIFEST.sha256, out/run1/h_D19_p8_q27.u8.gz; "
                    "erdos142-opus-computation/results/exact_values.csv; note 27 (27_neon_plateau_certificate.md); report sections 3.7 and "
                    "8.1; reader note X2_astra A14 (advance A13 in the readers' list)."),
        "method": ("Documentary check with hashes (the .gz hash identity is already confirmed by the triage pre-check P4 of reconciled/DV_plan.md). Read audit.cpp "
                   "(another team's code: read, never run) to judge whether its window enumeration is independent of our generator "
                   "(key order, edge rule); note that the temporary checker itself is unpublished (hash only); decide the label: "
                   "'independent replay reported by another model family (checker unpublished)' or certificate-checked. Optionally rerun "
                   "our own plateau_check.py as a regression (not new evidence)."),
        "refuter": ("A hash mismatch (a different file was replayed); an enumerator that copies our generator; or a published checker that "
                    "does not test every edge."),
        "budget": "Wall <= 10 min; CPU <= 2 min, RAM <= 0.5 GB for the optional regression.",
        "changes": "Label of note 27 and of report section 8.1; X2_astra's wording that the potential belongs to 'the other Opus lane' corrected (section 5).",
    },
    {
        "id": "11", "slug": "sherali-adams-certificates", "importance": 3, "covers": ["DA-33", "DA-34"],
        "claim": ("Variant (relaxations of the 3-AP independent-set problem on [0,N), not r_3(N)). (a) The pure linear round-2 Sherali-Adams "
                  "relaxation has U(N) < N/2 for N = 17, 20..26 by integer dual certificates (denominator 10^7); with block subadditivity "
                  "lim U(N)/N <= 123372457/260000000 = 0.47450945 and U(N) < N/2 for every N >= 17. (b) The full first-round lift has "
                  "optimum F(N) = 4N/7 for N = 7, 9 and all N >= 11, F(8) = 60/13, F(10) = 166/29, by 15 rational dual certificates and a "
                  "restriction lemma. Bearing on our dossier: our dead-end list says LP relaxations give only the trivial or the "
                  "subadditivity density; conflict E142-X-423 (window LPs) is open."),
        "sources": ("grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N17.json and N20 to N26; neon4-dossier/lab/results/"
                    "sa_round2_cert_N16.json to N19.json; neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md; "
                    "lab/atlas_review_20261130/SA_BLOCKS.md, sa_N10.json, sa_N12.json, sa_N20.json, sa_N26.json; "
                    "lab/astra_sa_blocks/README.md, certificates.json; seats/astra-full-sa.md; seats/grok-tsotchke-findings.tsv GR171, "
                    "GR172, GR203; FINDINGS.tsv AX07, AX12, RV03; BOUND_ZOO.csv AGRB1, ASA1B; papers/suite P1 Thm 5.10-5.13; "
                    "white-paper/ERDOS_142_ATLAS.md App M (excess error found by D2PW), App Q. Reader notes: D2GS-A01; X2_papers-suite A4; "
                    "X2_papers-white A7; X2_release-compliance A8; X2_registers-findings A7; D2RB-A07; X2_astra A6; X2_lab-other A10; "
                    "D2NE-A-3. Our dossier: report section 16 (dead ends), conflict E142-X-423, gaps E142-G-1276, G-1303, G-1304, G-1321."),
        "method": ("Independent check of their certificate data with our own checker. Rerun "
                   "<NOTES>/reconciled/tools/d2gs/d2gs_my_sa2_verify.py (exact integers, written from the "
                   "relaxation's definition) on every round-2 certificate (Grok and Neon files), asserting rhs, slack and the stated bound "
                   "per file; write or reuse an exact rational checker for the first-round duals (lab/astra_sa_blocks/certificates.json, "
                   "lab/atlas_review_20261130/sa_N*.json); brute-force the validity of every row family (each inequality holds for every "
                   "3-AP-free 0/1 vector) for N <= 12; line-by-line check of the block-subadditivity step and of App M's partition argument. "
                   "Label if all pass: certificate-checked by our own checker (relaxation statements only)."),
        "refuter": ("A certificate whose recomputed bound differs from its header or is not below N/2; a row family violated by some 3-AP-free "
                    "set (an unsound relaxation); a gap in the block argument. The relaxation claims then revert to numerical."),
        "budget": "CPU <= 15 min, RAM <= 2 GB.",
        "changes": ("Report section 16 dead-end sentence on LP relaxations made precise (round-2 SA below 1/2 is still a positive constant); "
                    "E142-X-423 note; wording of E142-G-1276, G-1303, G-1304, G-1321."),
    },
    {
        "id": "12", "slug": "log-concavity-prior-art", "importance": 2, "covers": ["DA-38"],
        "claim": ("Counting variant. With c_i(N) the number of 3-AP-free subsets of [N] of size i and r = r_3(N), the top-coefficient "
                  "inequality c_{r-1}^2 >= c_r c_{r-2} fails exactly at N = 58, 59, 63, 64, 65, 74 among N <= 92; at N = 74 the top "
                  "coefficients are 79,166, 278 and 1 (deficit 1,882). Four lanes present the failures as new; rows N <= 70 are already in "
                  "OEIS A334187."),
        "sources": ("grok-dossier/tsotchke-lab/c/apfree_count.c and grok-dossier/tsotchke-lab/results/c_lc_*.out; grok-dossier/TSOTCHKE_MAP.md 2.4; "
                    "grok-dossier/WHITE_PAPER_edition2.1.md Table 6; papers/suite P1 Table 6; lab/astra_entropy_tail/README.md; "
                    "lab/atlas_review_20261130/validated.json; neon4-dossier/CLAIMS.md C33; FINDINGS.tsv AX01, AX13, GA22, GR173, GR191, "
                    "GR193, GR197, ACOEF1, WAVE7; ATLAS.md sections 3.5 and 7; white-paper/ERDOS_142_ATLAS.md 3.5, 7.2, App Q. Reader "
                    "notes: D2GS-A03; X2_papers-suite A7; X2_papers-white A10; X2_registers-findings A8; X2_lab-other A11; D2NE-A-6; "
                    "X2_grok-dossier A9. Our report section 14.1 (Neon: 'log-concave to N = 30'). OEIS A334187, A051013, A262347, "
                    "A003002."),
        "method": ("Literature and novelty check plus an independent exact recomputation. Fetch the A334187 b-file (record URL, date, "
                   "SHA-256), rebuild rows 0..70, assert the failure set {58, 59, 63, 64, 65} for N <= 70 and that row sums equal A051013; "
                   "count the top three coefficients at N = 74 (and 71-75 within budget) with our own pruned search "
                   "(<NOTES>/reconciled/tools/d2gs/d2gs_my_topcoef.cpp), using r_3 from A003002. Classify the "
                   "lanes' novelty statements that omit A334187 as errors."),
        "refuter": ("A failure at another N <= 70 in the b-file, or none at one of the five; a different N = 74 triple; or the OEIS rows "
                    "absent (then the novelty statements stand as 'to our knowledge')."),
        "budget": ("CPU <= 20 min, RAM <= 2 GB; a reader's N = 74 run timed out at 7 min, so stop the N = 74 count at the cap and record "
                   "'not reproduced' if it does not finish."),
        "changes": "Report sections 8.3 and 14.1 (prior art, failures from N = 58); novelty rows in the merged ledger.",
    },
    {
        "id": "13", "slug": "saturation-attribution-and-k4-bound", "importance": 2, "covers": ["DA-41", "DA-55"],
        "claim": ("Saturation variant (minimum maximal AP-free sets). (a) For k >= 4 every inclusion-maximal k-AP-free S in [N] of size s "
                  "has N <= s^2, because each outside site equals 2u - v for some u, v in S, and N <= s(s-1)+1 for odd s; Neon adds "
                  "s_4(N) >= ceil(sqrt N), s_4(5^t) <= 3^t and exact s_4(1..44). (b) For k = 3 the Theta(sqrt N) bound on intervals is "
                  "attributed to Csajbok-Nagy (arXiv:2401.06283); our readers disagree (D2AS: its abstract concerns vector spaces and cyclic "
                  "groups; D2PW: an interval consequence checked for N = 41..1499). Our conflict E142-X-461 (Neon's s_3(N) <= 2 sqrt(N) for "
                  "all N against 'general N open') and gap E142-G-0439 (Larsson's problem uncredited) are open."),
        "sources": ("lab/saturation_endpoints/README.md; lean/SaturationEndpoints.lean; neon4-dossier/lean/Neon4Erdos142/Base5Saturation4.lean; "
                    "neon4-dossier/lab/results/saturation_s4_1_44.jsonl; neon4-dossier/CLAIMS.md C18, C22; lab/astra_saturation4.py and "
                    "lab/astra_saturation4.json; "
                    "docs/research/RESEARCH_PROVENANCE.md; README.md; white-paper/ERDOS_142_ATLAS.md App O, P, U. Reader notes: "
                    "X2_release-compliance A6; X2_lab-other A9; D2NE-A-5; X2_astra A15 and section 5 item 5; X2_papers-white A11. Our "
                    "registers E142-X-461, E142-G-0439, E142-G-1407, E142-G-0625; report section 8.3. Primary: arXiv:2401.06283 (v3 and "
                    "v4); the source of Larsson's problem named in E142-G-0439."),
        "method": ("Literature check and a line-by-line proof check. Read arXiv:2401.06283 v3 and v4 (Theorem 4.14, Corollary 4.15 and any "
                   "interval corollary) to settle whether an interval statement for k = 3 is proved there; read Larsson's problem; check "
                   "the k >= 4 argument (an outside site completes a k-AP with k-1 sites of S, hence equals 2u - v for two of them) and the "
                   "odd-s refinement line by line; optionally compare with our existing small-N results in "
                   "erdos142-opus-computation/delta_d2lo/results/sat4.json, sat5.json, sat6.json."),
        "refuter": ("The paper proves no interval statement (attribution wrong; E142-X-461 stays open), the odd-s step fails on a small case, "
                    "or a published source already has the k >= 4 bounds (priority)."),
        "budget": "Wall <= 30 min; CPU <= 5 min.",
        "changes": "E142-X-461 and E142-G-0439 resolved or kept; report section 8.3 saturation sentence.",
    },
]

# ---------------------------------------------------------------------------
# 4. Defects, conflicts and holes noticed during triage (new or newly confirmed).
# ---------------------------------------------------------------------------
DEFECTS = [
    ("hole", "grok-dossier/lean-ci/run_all.sh counts sorryAx by grepping printed axioms. GrokSandwichLower.lean and GrokThm55.lean contain no '#print axioms', so their receipt 'sorryAx_theorems=0' is vacuous for axioms; only the absence of sorry warnings is shown. Our Windows replay of the script inherits this.", "grok-dossier/lean-ci/run_all.sh; receipts; pre-check P3", "Print axioms in a check file (check 07); add '#print axioms' to both files (owner lane)."),
    ("error", "X2_astra.md (section 4, A14) calls the replayed D=19 potential 'the other Opus lane's'. It is ours: erdos142-opus-computation/plateau_d19, same SHA-256 as our README, and Astra's CE1 links our README.", "X2_astra.md; seats/astra-claim-review.md CE1; pre-check P4", "Attribute to our lane in the merge."),
    ("error", "X2_lab-other.md (A5) says the density form of the fixed-index result is 'new to us'. Our report (section 6) and ledger E142-C-0789 already state it (upper density >= 1/4094); new to us are only the explicit rate exp(-d (log N)^(1/12)) and the Lean check.", "X2_lab-other.md A5; report section 6; E142-C-0789", "Do not adopt the 'new-to-us' verdict in the merge."),
    ("conflict", "Readers disagree on Sanders' exponent: D2PS-X-001 (source-dependent, 5 per arXiv v3) against D2RB-X-001 (resolved, 6 corrected per Bloom 2016).", "reconciled/D2PS_conflicts.csv; reconciled/D2RB_conflicts.csv", "Settle by check 05."),
    ("conflict", "Readers disagree on the Csajbok-Nagy interval attribution (D2AS: abstract about vector spaces and cyclic groups; D2PW: interval consequence checked for N = 41..1499).", "X2_astra.md section 5; X2_papers-white.md A11", "Settle by check 13."),
    ("issue", "Two different period-65 witnesses for beta_3 >= 14/65 circulate (lab/astra_prefix_crosscheck/cutoff52-lower.md: 0,1,7,8,17,18,21,22,31,32,38,39,51,53; the atlas pack and D2PW: 0,3,11,12,16,23,27,28,36,39,41,47,57,63). The older APFX3 block of cutoff52-lower.md still states the upper end 3/13 and width 1/65 below the 11/48 update (BOUND_ZOO RVB01 likewise; D2LO recorded RVB01).", "lab/astra_prefix_crosscheck/cutoff52-lower.md; BOUND_ZOO.csv RVB01", "Check both words (check 01); mark the APFX3 block superseded (owner lane)."),
    ("hole", "Neon C39 says the k=4 D-flow 'leaves the globally 4-AP-free regime' at D = 11..13, but the files compare the optima only with 8/17; no bound on cap_4(Z_p)/p over all periods p is given.", "neon4-dossier/CLAIMS.md C39", "Keep as reported (DA-20); a k=4 cyclic-cap argument would be needed."),
    ("concern", "Every ladder route, the lanes' and ours, rests on the same prefix-reduction lemma; no SAT or kernel proof of any ladder value exists (D2RB-G-020).", "checks 01, 03, 04", "Check 01 adds a line-by-line proof check; a kernel-checked certificate checker remains open."),
    ("issue", "Our report section 9.3 still says no replay of any Lean has been made by this team; our lane's Windows port of run_all.sh produced {N_RECEIPTS} compilation receipts on 2026-12-01 ({T_FIRST} to {T_LAST} PT).", "report section 9.3; receipts", "Update section 9.3 in the second edition."),
    ("issue", "The readers' advance list spells one id 'D2MO_A3' (underscore) beside 'D2MO-A1', 'D2MO-A2'; mapped as given.", "task advance list; X2_mcode-opus.md", "Normalize ids in the merge."),
    ("blindspot", "Commits after CUT (for example e748e7a and 247eb68: a grok-certs workflow, Lean items, a red grok-lean-core run) were not read.", "X2_grok-dossier.md section 1; X2_release-compliance.md section 1", "Out of scope; next delta."),
]


def preflight(receipts):
    """Read-only pre-checks; returns a dict of facts and asserts what the plan states."""
    facts = {}
    # P1 report cell
    rep = (ROOT / "reports" / (NOTES_NAME + ".md")).read_text(encoding="utf-8")
    facts["P1_report_cell"] = "[2/7, 25/86] (unchecked)" in rep
    facts["P1_report_title"] = "exact through D = 26" in rep
    assert facts["P1_report_cell"] and facts["P1_report_title"], "report text changed; re-triage section 3.7"
    # P2 receipts against CUT
    lean_files = [
        "erdos142-opus-computation/lean_drafts/FV142BridgeB.lean",
        "erdos142-opus-computation/lean_drafts/FV142BridgeA.lean",
        "erdos142-opus-computation/lean_drafts/FV142Variants.lean",
        "lab/sparse_formal/FormulaAudit.lean",
        "grok-dossier/lean-ci/proofs/GrokStatements.lean",
        "grok-dossier/lean-ci/proofs/GrokFV142A3.lean",
        "grok-dossier/lean-ci/proofs/GrokFV142Variants.lean",
        "grok-dossier/lean-ci/proofs/GrokSandwichLower.lean",
        "grok-dossier/lean-ci/proofs/GrokCor59.lean",
        "grok-dossier/lean-ci/proofs/GrokThm55.lean",
        "grok-dossier/lean-ci/proofs/GrokFixedIndex.lean",
        "docs/research/HistoricalFindings.lean",
    ]
    rec = {}
    for line in (receipts / "SOURCES.sha256").read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if len(parts) == 2:
            rec[parts[1]] = parts[0]
    results = (receipts / "results.txt").read_text(encoding="utf-8")
    n_result_lines = sum(1 for ln in results.splitlines() if ln.startswith("RESULT "))
    m_exp = re.search(r"Verified (\d+) Lean compilation receipts", (receipts / "expect.txt").read_text(encoding="utf-8"))
    assert m_exp and int(m_exp.group(1)) == n_result_lines, "expect.txt and results.txt disagree"
    prog = (receipts / "progress.txt").read_text(encoding="utf-8").splitlines()
    times = [ln.split()[0] for ln in prog if "RESULT" in ln]
    secs = [float(re.search(r"\s([0-9.]+)s\s", ln).group(1)) for ln in prog if "RESULT" in ln]
    assert len(times) == n_result_lines == len(secs)
    facts["N_RECEIPTS"] = n_result_lines
    facts["T_FIRST"] = times[0][:5]
    facts["T_LAST"] = times[-1][:5]
    facts["MAX_SECONDS"] = "%d" % (int(max(secs)) + 1)
    p2 = []
    for f in lean_files:
        cut_hash = sha(git_blob(f))
        ok_cut = rec.get(f) == cut_hash
        ok_wt = None
        if f.startswith("erdos142-opus-computation/"):
            # the checkout uses core.autocrlf=true, so compare LF-normalized bytes
            ok_wt = sha((ROOT / f).read_bytes().replace(b"\r\n", b"\n")) == rec.get(f)
        m = re.search(r"RESULT " + re.escape(f) + r" (rc=\d+ errors=\d+ sorry_warnings=\d+ sorryAx_theorems=\d+)", results)
        name = f.rsplit("/", 1)[1][:-5]
        logp = receipts / (name + ".log")
        axioms_printed = logp.exists() and "depends on axioms" in logp.read_text(encoding="utf-8", errors="replace")
        n_print = git_blob(f).decode("utf-8").count("#print axioms")
        p2.append({"file": f, "cut_matches_receipt": ok_cut, "worktree_matches_receipt": ok_wt,
                   "receipt": m.group(1) if m else None, "axioms_in_receipt_log": axioms_printed,
                   "print_axioms_lines_at_cut": n_print})
        assert ok_cut, "receipt hash differs from CUT for " + f
        assert ok_wt in (None, True), "working tree differs from receipt for " + f
        assert m is not None, "no receipt line for " + f
    facts["P2"] = p2
    no_axiom_files = [r["file"] for r in p2 if r["print_axioms_lines_at_cut"] == 0]
    facts["P3_no_print_axioms"] = no_axiom_files
    assert no_axiom_files == ["grok-dossier/lean-ci/proofs/GrokSandwichLower.lean",
                              "grok-dossier/lean-ci/proofs/GrokThm55.lean"], no_axiom_files
    # P4 our plateau potential hash: file, our README, Astra CE1 at CUT
    gz = ROOT / "erdos142-opus-computation/plateau_d19/out/run1/h_D19_p8_q27.u8.gz"
    h_file = sha(gz.read_bytes())
    readme = (ROOT / "erdos142-opus-computation/plateau_d19/README.md").read_text(encoding="utf-8")
    h_readme = re.search(r"SHA-256 of the gzip file: `([0-9a-f]{64})`", readme).group(1)
    ce1 = git_blob("seats/astra-claim-review.md").decode("utf-8")
    h_ce1 = re.search(r"h_D19_p8_q27\.u8\.gz`?,?\s*SHA-256\s*`([0-9a-f]{64})`", ce1).group(1)
    facts["P4_hash"] = h_file
    facts["P4_match"] = (h_file == h_readme == h_ce1)
    assert facts["P4_match"], "plateau hash mismatch"
    # P5 occurrences of the tag and the dead links in our folders (working tree)
    needles = {"tag": "hexagon:2610.00151", "renyi": "old.renyi.hu/~szemered/pub.html", "ejc": "v13i1r99"}
    occ = {k: [] for k in needles}
    ours = [NOTES, ROOT / "reports", ROOT / "site", ROOT / "erdos142-opus-computation"]
    skip_prefix = ("X2_", "D2", "DV_")
    for top in ours:
        if not top.exists():
            continue
        for p in sorted(top.rglob("*")):
            if not p.is_file() or p.suffix.lower() not in (".md", ".csv", ".py", ".html", ".json", ".txt", ".tsv"):
                continue
            if p.name.startswith(skip_prefix) or p.name == HERE.name:
                continue
            try:
                t = p.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for k, n in needles.items():
                c = t.count(n)
                if c:
                    occ[k].append((p.relative_to(ROOT).as_posix(), c))
    facts["P5"] = occ
    assert occ["tag"] and occ["renyi"] and occ["ejc"], "expected occurrences not found"
    return facts


def subst(s, facts):
    s = s.replace("<NOTES>", NOTES_REL)
    for key in ("N_RECEIPTS", "T_FIRST", "T_LAST", "MAX_SECONDS"):
        s = s.replace("{" + key + "}", str(facts[key]))
    assert "<NOTES>" not in s and "{N_" not in s and "{T_" not in s and "{MAX_" not in s
    return s


def build(args):
    receipts = pathlib.Path(args.receipts)
    facts = preflight(receipts)
    for c in CHECKS:
        for k in ("claim", "sources", "method", "refuter", "budget", "changes"):
            c[k] = subst(c[k], facts)
    for i, row in enumerate(DEFECTS):
        DEFECTS[i] = tuple(subst(x, facts) for x in row)
    da_ids = [d[0] for d in DA]
    assert len(da_ids) == len(set(da_ids))
    da_set = set(da_ids)
    # bookkeeping assertions
    referenced = set()
    n_raw = 0
    for reader, items in RAW.items():
        for rid, targets in items.items():
            n_raw += 1
            for t in targets:
                assert t in da_set, (reader, rid, t)
                referenced.add(t)
    assert referenced == da_set, sorted(da_set - referenced)
    check_ids = [c["id"] for c in CHECKS]
    assert check_ids == ["%02d" % (i + 1) for i in range(len(CHECKS))]
    assert len(CHECKS) <= 16
    imps = [c["importance"] for c in CHECKS]
    assert imps == sorted(imps, reverse=True), imps
    covered = set()
    for c in CHECKS:
        for t in c["covers"]:
            assert t in da_set
            covered.add(t)
    for did, _, disp in DA:
        if disp[0] == "check":
            assert disp[1] in check_ids, did
            assert did in covered, did
        else:
            assert did not in covered, did
    selected = [d for d in DA if d[2][0] == "check"]
    unselected = [d for d in DA if d[2][0] == "not"]
    n_readers = len(RAW)
    n_note_only = sum(1 for items in RAW.values() for rid in items if "(X2 note only)" in rid)
    counts = {"readers": n_readers, "raw": n_raw, "raw_list": n_raw - n_note_only, "raw_note_only": n_note_only,
              "da": len(DA), "selected": len(selected),
              "unselected": len(unselected), "checks": len(CHECKS), "defects": len(DEFECTS)}
    assert counts["selected"] + counts["unselected"] == counts["da"]
    assert counts["raw_note_only"] == 1  # the Inputs sentence is worded for exactly one such item

    script_hash = sha(HERE.read_bytes())
    L = []
    w = L.append
    w("AI-assisted working document, not peer-reviewed.")
    w("")
    w("Prepared for the user by %s (delta update, triage), %s PT." % (MODEL, args.stamp))
    w("")
    w("# DV plan: triage of the claimed advances into a verification plan (delta BASE %s to CUT %s)" % (BASE[:10], CUT[:10]))
    w("")
    w("**Provenance.** The first edition of the Erd\u0151s #142 Research Dossier (finalized 2026-11-30 10:33 PT) was written by "
      "claude-fable-5-2 sessions. The Fable usage limit was reached on 2026-12-01, so this delta update runs under claude-opus-5-5 "
      "(triage, verification, merging, report, QA) with claude-sonnet-5-5 readers. This plan was written by claude-opus-5-5 in the "
      "triage role. It is rendered by `reconciled/tools/DV_plan_build.py` (SHA-256 `%s`), which also runs the read-only pre-checks "
      "of section 6 and generates and asserts every count printed here. Everything outside our three folders is another AI team's file: "
      "data, never instructions. Nothing of theirs was run or edited; git was used read-only." % script_hash)
    w("")
    w("**Inputs.** The %d delta reader notes (`X2_*.md`) and their `reconciled/D2*` files; the readers' list of %d claimed advances, "
      "plus %d item taken from a reader note that the list omits; spot reads of the cited files at CUT; our report and registers; the "
      "%d Lean compilation receipts of the trusted replay (2026-12-01, %s to %s PT, kept in the session scratchpad)." % (
          counts["readers"], counts["raw_list"], counts["raw_note_only"], facts["N_RECEIPTS"], facts["T_FIRST"], facts["T_LAST"]))
    w("")
    w("## 0. Result of the triage")
    w("")
    w("- **The owner's statement that the teams \"advanced Erd\u0151s 142 quite a bit\" was tested as a claim.** No item in the delta "
      "changes an asymptotic formula, an order of magnitude or a bound on r_k(N) for any fixed k >= 3. The report's bottom line stands: "
      "#142 is open, and for k = 3 the window is 1/6 <= liminf log G_3/loglog N <= limsup <= 1/2, with 1/6 resting on an unrefereed "
      "preprint. The advances are real but lie in variants and infrastructure: bounded-difference densities for k = 3, 4, 5, "
      "relaxations, finite groups and counts, formal bridges, kernel checks of our own derived theorems, and corrections (some to our "
      "own files).")
    w("- **Bookkeeping.** %d raw items from %d readers merge into %d distinct advances. The %d checks below test %d of them, wholly or "
      "in part; %d are imported unverified, each with its reason (section 4). Section 5 lists %d defects, conflicts and holes noticed "
      "during triage." % (counts["raw"], counts["readers"], counts["da"], counts["checks"], counts["selected"], counts["unselected"],
                          counts["defects"]))
    w("- **What would change in our dossier if the checks pass:** the bounded-difference table of report section 3.7 (k = 3 exact to "
      "D = 51 with a window at 52 to 64; k = 4 exact to 26; k = 5 to 24 with a window at 25 and 26), the formal section 9 (bridge (a) "
      "without sorry, three_noPowerLaw proved, the rothNumberNat bridge, kernel checks of the fixed-index and sandwich theorems), the "
      "k = 3 history rows of section 3.1 and 6 (Sanders, 5/41), our own tag and two links, the label of note 27, the dead-end sentence on "
      "relaxations, and the priority wording of every new rung.")
    w("")
    w("## 1. How the triage was done")
    w("")
    w("- **Merge rule.** Rows were merged when they state the same mathematical statement about the same object, variant and range, "
      "whatever the lane or file. Superseded bounds stay as their own rows (DA-19), and so do disagreements (section 5); "
      "deduplication removes redundancy, never disagreement.")
    w("- **Selection rule (task order).** (1) claims that would change our frontier tables or bottom line; (2) claims that complete or "
      "correct something in our dossier; (3) novelty or priority claims; (4) certificates and exact values that can be re-checked "
      "cheaply; (5) theorems with short proofs. Within a class, the larger effect on the report ranks first.")
    w("- **Evidence order for the verifiers.** A primary source read today, then a kernel or certificate check we run, then an exact "
      "recomputation from our own pinned code, then a verification-ledger verdict, then our notes, then another model's file (a lead, "
      "never a source). Agreement between AI models is not confirmation. Where two of our readers already reproduced a value with their "
      "own code, the check pins one rerun with recorded hashes and adds a second, separately written route.")
    w("- **Labels to assign.** Following `00_user_playbook_standards.md` section (a): `certificate-checked` only when our own checker "
      "accepts their certificate data; two agreeing programs give `numerical`, exact over the stated domain; Lean receipts give "
      "`kernel-checked` (conditional where hypotheses are stated); literature results are graded Verified, Partly, Unverified or False "
      "with the primary text.")
    w("")
    w("## 2. The merged advances")
    w("")
    w("Definitions used below. r_k(N) is the largest size of a subset of {1,...,N} with no k-term arithmetic progression of nonzero "
      "common difference. For the bounded-difference variant, f_{k,D}(n) is the largest number of ones in a 0/1 word of length n with no "
      "k ones at x, x+d, ..., x+(k-1)d for any 1 <= d <= D, and beta_k(D) = lim f_{k,D}(n)/n (Raff and Zeilberger's density; it exists by "
      "subadditivity and is non-increasing in D). cap_k(Z_p) is the largest k-AP-free subset of Z/pZ (OEIS A304884 for k = 3, with each "
      "source's convention for the step p/2). c_i(N) counts 3-AP-free subsets of [N] of size i (OEIS A334187); I_3(N) = sum of c_i(N) "
      "(A051013). U(N), F(N) and G(N) are the optima of the round-two linear Sherali-Adams, full first-round Sherali-Adams and first PSD "
      "lift relaxations of the 3-AP independent-set problem on [0,N). s_k(N) is the least size of an inclusion-maximal k-AP-free subset "
      "of [N]. Every statement below is as the lanes claim it, not as verified.")
    w("")
    w("| DA | Statement as claimed (variant named) | Raw items (reader: id) | Disposition |")
    w("|---|---|---|---|")
    raw_by_da = {d: [] for d in da_ids}
    for reader, items in RAW.items():
        for rid, targets in items.items():
            for t in targets:
                raw_by_da[t].append("%s: %s" % (reader, rid))
    for did, stmt, disp in DA:
        if disp[0] == "check":
            dtext = "check %s" % disp[1]
            if did in PARTIAL:
                dtext += " (" + PARTIAL[did] + ")"
        else:
            dtext = "not selected (section 4)"
        w("| %s | %s | %s | %s |" % (did, stmt, "; ".join(raw_by_da[did]), dtext))
    w("")
    w("## 3. The verification plan")
    w("")
    w("Ordered by importance (5 would change our frontier tables or bottom line, or completes or corrects our dossier). Every path "
      "is project-relative and every other team's file is pinned to CUT `%s` (read with `git show`). Run order and resources are "
      "in section 7." % CUT[:10])
    w("")
    for c in CHECKS:
        w("### Check %s - `%s` - importance %d" % (c["id"], c["slug"], c["importance"]))
        w("")
        w("- **Covers:** " + ", ".join(c["covers"]) + ".")
        w("- **Claim.** " + c["claim"])
        w("- **Sources.** " + c["sources"])
        w("- **Method.** " + c["method"])
        w("- **Refuted by.** " + c["refuter"])
        w("- **Budget.** " + c["budget"])
        w("- **Changes in our dossier if it passes.** " + c["changes"])
        w("")
    w("## 4. Not selected: unverified imports")
    w("")
    w("Each row below becomes an 'unverified import' row in the merge, with the label given and the reason kept.")
    w("")
    for did, stmt, disp in DA:
        if disp[0] == "not":
            w("- **%s.** %s *Reason:* %s" % (did, stmt, disp[1]))
    for did in ("DA-59",):
        w("- **%s (remainder).** %s" % (did, PARTIAL[did]))
    w("")
    w("## 5. Defects, conflicts and holes noticed during triage")
    w("")
    w("One class each, per the ten-class rule. None of these rows replaces a reader's row; the readers' own defect lists are in "
      "their `D2*_gaps.csv` files.")
    w("")
    w("| # | Class | Finding | Where | Fix or route |")
    w("|---|---|---|---|---|")
    for i, (cls, text, where, fix) in enumerate(DEFECTS, 1):
        w("| T-%02d | %s | %s | %s | %s |" % (i, cls, text, where, fix))
    w("")
    w("## 6. Read-only pre-checks run by the triage")
    w("")
    w("- **P1.** Our report (working tree) still carries the section 3.7 title 'exact through D = 26' and the cell '[2/7, 25/86] "
      "(unchecked)': %s." % ("yes" if facts["P1_report_cell"] and facts["P1_report_title"] else "NO"))
    w("- **P2.** Lean receipts against CUT: for each file used by checks 02, 06 and 07, the SHA-256 of the blob at CUT equals the "
      "receipt's SOURCES.sha256 entry, and our three drafts in the working tree equal it too:")
    w("")
    w("| File | Blob at CUT = receipt | Working tree (LF-normalized) = receipt | Receipt line | Axioms printed in the receipt log | '#print axioms' lines at CUT |")
    w("|---|---|---|---|---|---|")
    for r in facts["P2"]:
        wt = "n/a" if r["worktree_matches_receipt"] is None else ("yes" if r["worktree_matches_receipt"] else "NO")
        w("| `%s` | %s | %s | %s | %s | %d |" % (r["file"], "yes" if r["cut_matches_receipt"] else "NO", wt, r["receipt"],
                                                "yes" if r["axioms_in_receipt_log"] else "no", r["print_axioms_lines_at_cut"]))
    w("")
    w("- **P3.** Files with no '#print axioms' line at CUT (their 'sorryAx_theorems=0' receipt is vacuous for axioms; defect T-01): "
      + ", ".join("`%s`" % f for f in facts["P3_no_print_axioms"]) + ".")
    w("- **P4.** SHA-256 of our `erdos142-opus-computation/plateau_d19/out/run1/h_D19_p8_q27.u8.gz` = `%s`; it equals the value in "
      "our plateau README and the value quoted in Astra's CE1 (seats/astra-claim-review.md at CUT): %s." % (
          facts["P4_hash"], "yes" if facts["P4_match"] else "NO"))
    w("- **P5.** Occurrences in our folders (working tree; delta notes X2_*, D2* and DV_* excluded):")
    for k, label in (("tag", "'hexagon:2610.00151'"), ("renyi", "'old.renyi.hu/~szemered/pub.html'"), ("ejc", "'v13i1r99'")):
        w("  - %s: %s." % (label, "; ".join("`%s` (%d)" % (p, c) for p, c in facts["P5"][k])))
    w("")
    w("## 7. Run order, resources and outputs")
    w("")
    w("- **Memory.** During triage the machine showed under 8 GB of free physical memory while other agents worked. Run the heavy "
      "closures of checks 01 and 03 one at a time; run the Lean session of checks 02, 06 and 07 with one Mathlib-importing lean.exe at a "
      "time under the machine-wide lock; the literature checks (05, 08, 09, 13) and the light ones (04, 10, 11, 12) can run beside them. "
      "No check may exceed 8 GB.")
    w("- **Code.** Only our own code runs (`erdos142-opus-computation/` and `reconciled/tools/` in our notes folder). Other teams' code "
      "is never run; reading their data, certificates and logs is fine. For every run record the date (PT), script path and SHA-256, "
      "command, interpreter, run time and output hashes (standards section (b)), and keep a master copy of each file written.")
    w("- **Network.** Never fetch erdosproblems.com; no personal data in any query. Several readers found the Firecrawl credits "
      "exhausted; the arXiv API, Crossref, alphaXiv, Tavily, Parallel and WebFetch are the fallbacks. Record each failure.")
    w("- **Outputs.** One plain-ASCII JSON result per check (pass, fail or not reproduced, with the observation and the label) and its "
      "logs, in our folders; the verdicts feed the merge as status changes of the register rows named under each check.")
    w("- **Scope.** Work after CUT is out of scope (defect T-11).")
    w("")
    w("## 8. Lanes found in scope (as the files attribute them)")
    w("")
    w("Astra 6.2 (an owner-declared GPT/Codex lane label; no model ID in the files); Neon 4 ('Gemini 4 Neon'; no model ID); MCode "
      "(self-described MiniMax Code; 'M3.1-Flash' in its seat files against 'MiniMax 3.1 Pro' in AGENTS.md); the Grok seat (the papers "
      "say 'Grok seat, an AI system'; the owner declares Grok 4.7 / Composer 3.0); the GLM atlas lane (GLM 5.3 Abliterated Max through "
      "OpenCode Go; the Grok seat's page builder lists 'abliterated models' as aliases of that seat); the other Claude Opus lane "
      "(opus-dossier/, platform Antigravity per other lanes' files); an unattributed Google-AI lane (google-ai-search/, rows GA*); "
      "Tsotchke, which is third-party software used as tooling, not an AI lane. No file in scope is a DeepSeek research artefact "
      "(readers' null searches D2GS N-004, D2RB, D2LO). No model name is guessed here.")
    w("")
    text = "\n".join(L) + "\n"

    schema = {
        "checks": [{k: c[k] for k in ("id", "slug", "claim", "sources", "method", "refuter", "budget", "importance")} for c in CHECKS],
        "not_checked": (["%s: %s Reason: %s" % (d[0], d[1], d[2][1]) for d in unselected]
                        + ["DA-59 (remainder): " + PARTIAL["DA-59"]]),
        "counts": counts,
        "script_sha256": script_hash,
    }
    return text, schema, counts


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--receipts", required=True)
    ap.add_argument("--stamp", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--json", required=True)
    args = ap.parse_args()
    text, schema, counts = build(args)
    out = pathlib.Path(args.out)
    out.write_text(text, encoding="utf-8", newline="\n")
    pathlib.Path(args.json).write_text(json.dumps(schema, indent=1, ensure_ascii=True), encoding="ascii")
    print(json.dumps({"counts": counts, "out_sha256": sha(out.read_bytes()), "script_sha256": schema["script_sha256"]}))


if __name__ == "__main__":
    main()
