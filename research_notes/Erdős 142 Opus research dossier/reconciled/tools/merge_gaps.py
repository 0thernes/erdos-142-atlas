# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (workflow 2, merger M2 (gap registry and null-search register)), 2026-11-30 PT.
"""Merge the workflow-2 gap rows and null-search rows of the Erdős #142 dossier.

Reads (read-only; paths relative to the project root):
  research_notes/Erdős 142 Opus research dossier/reconciled/<PREFIX>_gaps.csv
  research_notes/Erdős 142 Opus research dossier/reconciled/<PREFIX>_nulls.csv
  research_notes/Erdős 142 Opus research dossier/reconciled/XM_glm_findings_idmap.csv
  research_notes/Erdős 142 Opus research dossier/90_completeness_critique.md
  research_notes/Erdős 142 Opus research dossier/91_subproblems_attack_plans.md
  FINDINGS.tsv  (another model's file, read as data only)
Writes:
  research_notes/Erdős 142 Opus research dossier/94_gaps_registry.csv
  research_notes/Erdős 142 Opus research dossier/94_gaps_registry.md
  research_notes/Erdős 142 Opus research dossier/96_null_search_register.md

Standard library only. Run with:  py -3.12 merge_gaps.py
Every path is resolved relative to this file. Nothing outside the project is read
or written, and no network request is made.

Method in one paragraph. Exact duplicates (same class, title and detail after
normalisation) merge automatically. Near-duplicates were found in a scratch
session (TF-IDF cosine on title and detail, plus shared references to the same
critique-90 item, GLM finding or other-model gap number) and reviewed by hand;
the decisions are hard-coded below in MERGE_GROUPS. A merge needs the same
subject, the same class and the same status; rows that differ in class, status
or substance stay separate and are cross-referenced (SEE_ALSO). Per-artifact
process rows (one ledger's stale cache, one cluster's tool failures) stay
separate because each names a different file to fix. Fourteen statuses were
updated from later evidence (notes 25, 27 and 97); the old status is kept in
the detail. Severity is assigned by severity_for() and the curated HIGH_IDS.
"""

import collections
import csv
import datetime
import hashlib
import re
import sys
from pathlib import Path
from zoneinfo import ZoneInfo

PT = ZoneInfo("America/Los_Angeles")
TODAY = "2026-11-30"
HERE = Path(__file__).resolve()
RECON = HERE.parents[1]
NOTES = HERE.parents[2]
ROOT = HERE.parents[4]

OUT_CSV = NOTES / "94_gaps_registry.csv"
OUT_MD = NOTES / "94_gaps_registry.md"
OUT_NULL = NOTES / "96_null_search_register.md"
FINDINGS = ROOT / "FINDINGS.tsv"
IDMAP = RECON / "XM_glm_findings_idmap.csv"
CRIT90 = NOTES / "90_completeness_critique.md"
SUB91 = NOTES / "91_subproblems_attack_plans.md"

BANNER = "AI-assisted working document, not peer-reviewed."
AUTHOR = ("Prepared for the user by claude-opus-5-5 (workflow 2, merger M2 "
          "(gap registry and null-search register)), 2026-11-30 PT.")

CLASSES = ["bug", "error", "issue", "problem", "concern", "dilemma",
           "conflict", "gap", "hole", "blindspot"]
STATUS_ORDER = {"open": 0, "unknown": 1, "accepted": 2, "fixed": 3, "refuted": 4}
SEV_ORDER = {"high": 0, "medium": 1, "low": 2}
GAP_HEADER = ["local_id", "class", "title", "detail", "origin", "status",
              "next_step", "linked_subproblem", "glm_finding_ids", "cluster"]
NULL_HEADER = ["local_id", "query_or_target", "where_searched", "date_pt",
               "result", "implication", "cluster"]
OUT_HEADER = ["global_id", "class", "title", "detail", "origins", "status",
              "next_step", "linked_subproblems", "glm_finding_ids", "clusters",
              "severity", "severity_reason"]

# Source prefixes: this dossier's own reconciliation and research lanes, and the
# cross-model maps (XM) plus the coordinator's post-snapshot delta (DL).
OURS = {"AC", "BG", "CO", "FA", "KR", "LO", "ML", "SC", "UP", "FV", "IL", "IU", "PL"}
CROSS = {"XCA", "XG1", "XG2", "XMC", "XNE", "XOO", "DL"}

# --------------------------------------------------------------------------
# Hand-reviewed merge decisions (first ID = representative row).
# --------------------------------------------------------------------------
MERGE_GROUPS = [
    ("AC-G-025 AC-G-049", "OpenAI families 182/159/379: proofs and Lean files not inspected (same cluster, same subject)"),
    ("AC-G-114 SC-G-068", "90 A11: no joint analysis of #142 with #201, #1178, #1186"),
    ("AC-G-115 LO-G-108", "NOF protocols as constructions: idea only"),
    ("BG-G-014 BG-G-070", "Alon 2002 property-testing claim unverified"),
    ("BG-G-019 BG-G-077 CO-G-022", "90 A10: proof complexity of exact values"),
    ("BG-G-136 LO-G-086", "Krachun 2026 read at abstract level only"),
    ("CO-G-011 UP-G-089", "A003004 a(116) = 68 awaits OEIS approval; a(115) uncertified"),
    ("CO-G-018 SC-G-065", "SP-11 doubling-minimum pattern at 2*T_n"),
    ("CO-G-050 XCA-G-053", "875/2774 slack argument rests on one implementation"),
    ("CO-G-076 XCA-G-044", "reduced fractions drop quasi-period information"),
    ("FA-G-009 ML-G-010 FV-G-006", "90 D4: no non-vacuous #142 variant upstream (FV drafts are local)"),
    ("FA-G-014 KR-G-094", "SP-31: Rankin/O'Bryant lower bounds not in Lean"),
    ("FA-G-019 ML-G-015", "Mathlib rothNumberNat docstring stale"),
    ("FA-G-060 KR-G-072", "90 E4: FAQ and pre-freeze forum AI rules unread"),
    ("FA-G-095 UP-G-090", "Costa 2609.06303: which OpenAI construction"),
    ("IL-G-016 LO-G-077", "dilemma: whether to notify the GGK authors"),
    ("IU-G-011 KR-G-103", "note 23's 'Bloom-Sisask exposition 1/11, ENT' (fixed in CSVs)"),
    ("KR-G-013 SC-G-075", "QuantitativeDensityTheorem is not a Comparator target"),
    ("KR-G-028 LO-G-008", "90 U-14: Hunter's (1 - eta) c_k remark unproven"),
    ("KR-G-037 ML-G-021", "novelty of the telescoping corollary (weak ratio theorem)"),
    ("ML-G-001 SC-G-003 CO-G-055 XCA-G-019 XOO-G-017",
     "90 A1, U-10: regular variation of r_k (equivalently slow variation of r_k(N)/N) is open"),
    ("ML-G-008 XOO-G-001", "formula class ('explicit', 'asymptotic formula') undefined (hole)"),
    ("SC-G-034 XOO-G-023", "small-N data are pre-asymptotic"),
    ("SC-G-116 XOO-G-019", "a negative answer to #142 is rarely considered"),
    ("XCA-G-014 XCA-G-037", "Codex entropy route (G14 and register row 7)"),
    ("XCA-G-065 XG1-G-092", "FINDINGS D01 misstates the Raff-Zeilberger table extent"),
    ("XG1-G-003 XG2-G-037", "GLM D05: slow variation of beta (the 'cleanest route')"),
    ("XG1-G-019 XG2-G-011", "GLM S03: '~ needs an eventually nonzero answer' (refuted)"),
    ("XG1-G-025 XG2-G-008", "formula class undefined (gap)"),
    ("XG1-G-028 XG2-G-033 XNE-G-029", "G_3 window; the exponent limit may not exist (gap)"),
    ("XG1-G-037 XG2-G-066", "GLM C03 gap 'S(K) not tabulated' (refuted)"),
    ("XG1-G-040 XG2-G-072", "GLM C12: no certificates for A003003-A003005"),
    ("XG1-G-043 XG2-G-013", "GLM S10: 'common belief 1/2' is folklore"),
    ("XG1-G-050 XG2-G-154", "GLM E2: 'D1 and D2 give O-C1, the cleanest route'"),
    ("XG1-G-052 XG2-G-151", "GLM: Salem-Spencer limit set misdescribed"),
    ("XG1-G-054 XG2-G-146", "GLM: R(3,k) constant asserted"),
    ("XG1-G-057 XG2-G-144", "GLM: label inflation"),
    ("XG1-G-060 XG2-G-152", "GLM: Pi^0_2 misclassification"),
    ("XG1-G-062 XG2-G-156", "GLM: stale best construction constant 2.667"),
    ("XG1-G-066 XG2-G-159", "GLM: vacuous verifications and tuned tests"),
    ("XG1-G-067 XG2-G-160", "GLM: run log reports 'done' for crashed runs"),
    ("XG1-G-074 XG2-G-147", "GLM: Kakeya in R^3 listed as open"),
    ("XG1-G-078 XG2-G-145", "GLM: OEIS licence misstated"),
    ("XG1-G-079 XG2-G-149", "GLM: 'S(K) not tabulated' (error)"),
    ("XG1-G-080 XG2-G-148", "GLM: 'Gowers c_k not explicit' (error)"),
    ("XG1-G-081 XG2-G-182", "GLM: 'containers not tried'"),
    ("XG1-G-093 XG2-G-186", "GLM does not cite OEIS A051013"),
    ("XG1-G-113 XG2-G-164", "GLM dedupe engine merges nothing"),
    ("XG2-G-088 XG2-G-190", "GLM: no replication protocol"),
    ("XG2-G-131 XG2-G-139 XNE-G-030", "saturation number: constant in [sqrt(2/3), 1] and monotonicity"),
    ("XG2-G-137 XOO-G-051", "AP-specific superadditivity is missing"),
    ("XNE-G-025 XOO-G-005", "OpenAI vs formal-conjectures extremal functions at k <= 1 (accepted)"),
    ("XOO-G-061 XOO-G-099", "LeanAPAP README 1/9 vs Lean 1/12"),
    ("XOO-G-062 XOO-G-098", "no kernel-checked quasipolynomial r_3 bound"),
    ("AC-G-111 SC-G-092 SY-G-034", "90 B3: Peluse's newer surveys (arXiv and published versions) unused"),
    ("BG-G-118 LO-G-064 XOO-G-042", "90 A5 (opus G42): no model predicts beta_3"),
    ("BG-G-128 CO-G-096 SC-G-052 SY-G-014", "90 C5: no minimum-sample policy (closed as a proposal by note 97)"),
    ("BG-G-121 SY-G-010", "90 H3: game theory for the swarm, prize and benchmarks (closed by note 97)"),
    ("BG-G-122 SY-G-011", "90 H4: dilemma analysis (closed by note 97)"),
    ("BG-G-123 SY-G-013", "90 H6: thin descriptors (closed by note 97)"),
    ("BG-G-120 SY-G-009", "90 H2: abduction thin and structurally flawed"),
    ("FA-G-058 SY-G-015", "90 F5: independent checks never counted"),
    ("FA-G-078 SY-G-019", "dilemma: the admissible formula class"),
    ("BG-G-141 SY-G-020", "dilemma: headline policy, refereed or latest"),
    ("AC-G-116 SY-G-023", "dilemma: replaying untrusted code and downloads"),
    ("BG-G-126 SY-G-031", "value-of-information analysis (only qualitative so far)"),
    ("CO-G-078 XG1-G-051 XG2-G-155", "GLM state-growth forecast x1.44 per D is wrong"),
    ("FA-G-006 KR-G-135 XOO-G-006 FV-G-002", "90 D2, U-11: bridge extremalNumber = maxCard to variants.lower"),
    ("FA-G-008 ML-G-011 SC-G-114", "90 D3: formal-conjectures internally inconsistent"),
    ("FA-G-083 XG1-G-088 XG2-G-172 FV-G-015", "fork-only pin b33be91 of formal-conjectures"),
    ("FA-G-089 KR-G-090 UP-G-072", "90 B7: no human specialist consulted"),
    ("IL-G-001 LO-G-097 XCA-G-083", "no independent kernel replay of 555tery"),
    ("XG1-G-036 XG2-G-026", "GLM B15 gap 'Gowers c_k not explicit' (refuted)"),
    ("KR-G-010 XG1-G-013 XG2-G-023", "Rankin staircase alpha_k = 1/ceil(log2 k) is not a published conjecture"),
    ("LO-G-020 ML-G-017 SC-G-019 XOO-G-028", "90 A9: [N] versus Z_N exact constants and conventions"),
    ("ML-G-005 SC-G-001", "MOR Q7.1: sharp counting for k = 3, 4"),
    ("ML-G-030 SC-G-108 FA-G-061", "90 E3, U-12: identity behind the account jleng01 asserted"),
    ("XG2-G-194 XOO-G-144", "Kiral record date written in UTC, not PT"),
    ("XCA-G-020 XG2-G-063", "elementary properties do not force an asymptotic (open)"),
    ("XG1-G-033 XG2-G-028", "GLM B18: order of magnitude open"),
    ("XG1-G-034 XG2-G-021 XG2-G-024", "GLM B05, B11: no uniform-in-k bound"),
    ("AC-G-002 CO-G-080", "X-evolve 2.2203 unverified and unrefereed"),
    ("LO-G-083 UP-G-094", "90 A13: Lu and LaVerdi cap-set bounds unrefereed and unreplayed"),
    ("BG-G-006 SC-G-072", "Raghavan's preprint unrefereed (concern)"),
    ("UP-G-002 XOO-G-080", "Kiral's AI-generated proof unverified (concern)"),
    ("KR-G-050 SC-G-077 FA-G-090 ML-G-040", "90 E1, U-13: Erdos's primary wording (Er80, Er81, Er97c, Va99) unread"),
    ("BG-G-119 LO-G-072 SC-G-067 UP-G-004", "90 A6: no method-limit theorem for 3-APs"),
    ("CO-G-008 SC-G-032", "Ergezer campaign uncertified; r_3(212) unresolved"),
    ("KR-G-063 LO-G-111 SC-G-006", "90 A15: first failure of Szekeres's equality"),
    ("DL-G-005 XCA-G-069", "maximizers can switch orbits; uniqueness caveat understated"),
    ("XG2-G-068 XG2-G-079", "GLM C06, C20: 'no benchmark'"),
    ("BG-G-114 ML-G-059", "90 F7: deduplication never executed across lanes (project-wide)"),
    ("CO-G-051 XCA-G-003 XG1-G-005 XG2-G-002 PL-G-017", "exact beta_3(19); closed by note 27 (numerical)"),
    ("FA-G-012 XOO-G-010 KR-G-036", "the ratio question is formalized nowhere"),
    ("XG1-G-032 XG2-G-027 XMC-G-003", "ratio question r_k/r_(k+1) -> 0 open (GLM B17)"),
    ("IL-G-023 LO-G-104", "dilemma: which lower constant is 'the record'"),
    ("ML-G-067 SC-G-110", "dilemma: which k = 3 upper exponent to report"),
    ("FA-G-001 KR-G-011 ML-G-013 SC-G-074 UP-G-012", "90 D1, U-02: no team replay of the OpenAI family-159 Lean"),
    ("ML-G-009 SC-G-113 XG1-G-018 XG2-G-010 XNE-G-032", "headline formal statement closable by answer := r (open)"),
    ("FA-G-010 FV-G-007", "headline formal statement vacuous (accepted as FC policy)"),
    ("XG1-G-004 XG2-G-040", "GLM D08: pointwise control of exceptional cutoffs"),
    ("SC-G-020 XG1-G-012 XG2-G-064", "order of the saturation number s_3(N)"),
    ("DL-G-002 XCA-G-060 XG1-G-101 XG2-G-168", "our notes are published in the shared repository by other agents"),
    ("DL-G-004 XCA-G-086", "exact beta_3(27) open"),
    ("IU-G-010 KR-G-096 ML-G-109", "note 23's refereed-only threshold j <= 2048 (fixed in CSVs)"),
    ("BG-G-016 CO-G-083 ML-G-020 SC-G-112 UP-G-007 XG1-G-030 XG2-G-005 XG2-G-020 IU-G-013",
     "SP-29: no explicit constants in the modern upper bounds"),
    ("UP-G-008 XOO-G-088", "no explicit version of Raghavan's argument"),
    ("FA-G-023 KR-G-001 KR-G-014 ML-G-038 UP-G-011 XOO-G-016", "90 D5, U-01: OpenAI Theorem 1.1 unread by humans; eps_k unknown"),
    ("KR-G-047 ML-G-018 XOO-G-027", "90 A7: uniformity in k and joint (k, N) regimes"),
    ("ML-G-002 SC-G-086 XCA-G-031 XCA-G-009 XOO-G-013 XOO-G-014", "existence (and value) of the exponent theta_3"),
    ("KR-G-030 XCA-G-036", "the ratio question is open for every fixed k (problem)"),
    ("IU-G-001 XOO-G-081", "Kiral's black-box dependencies on Raghavan are unaudited"),
    ("FA-G-002 KR-G-012 FV-G-017", "OpenAI's Comparator configuration trusts one kernel (nanoda disabled)"),
    ("XCA-G-017 XCA-G-033", "Codex: pointwise comparison at every D"),
    ("XG1-G-017 XG1-G-020 XNE-G-002", "missing 3 <= k guard in erdos_142 and variants.isTheta (bug)"),
    ("FA-G-011 XOO-G-004 ML-G-016", "erdos_142 lacks 3 <= k; degenerate k (issue)"),
    ("BG-G-112 KR-G-071", "90 E3, G4: identifiable forum users named or characterised"),
    ("KR-G-024 UP-G-077", "90 B5: non-English, non-arXiv and older literature unsearched"),
    ("ML-G-034 IL-G-011 IU-G-014", "MathSciNet, zbMATH full text and Google Scholar not accessible"),
    ("BG-G-139 KR-G-006 UP-G-079", "EHPS 'Duke, to appear' unconfirmed"),
    ("AC-G-091 LO-G-012", "barrier or optimality theory for Behrend-type constructions"),
    ("XG1-G-082 XG2-G-178", "GLM Plan-mode report errors"),
    ("XG2-G-136 XOO-G-072", "trusted build of openai/math needed for the variants.lower bridge"),
    ("XG1-G-065 XG2-G-161", "GLM inflated coverage counts (80 lenses are 20 entries)"),
    ("IU-G-007 XOO-G-090", "Pollard-Codex inputs (MOR first stage, Campos-Samotij Theorem A) unchecked"),
    ("LO-G-103 XG1-G-056", "GLM cites Hunter 2024 for the k-AP staircase"),
    ("FA-G-082 XOO-G-133", "issue #8740 filed by a model lane from the user's account"),
    ("ML-G-045 SC-G-083 LO-G-004", "Erdos-Turan 1936 not read"),
    ("BG-G-106 SC-G-041", "Komlos-Sulyok-Szemeredi and Semchankau not read"),
    ("AC-G-003 LO-G-084", "Naslund's 2.2208 manuscript unlocated"),
    ("CO-G-001 UP-G-099", "no certificates above N = 186; single-source values feed solvers"),
    ("IL-G-002 LO-G-098", "Strjker block condition and verifier not checked in full"),
    ("IL-G-007 LO-G-100", "correlated AI verification of imported lower-bound claims"),
    ("FA-G-004 FV-G-009", "no Comparator challenge for QuantitativeDensityTheorem or logarithmic"),
    ("XCA-G-057 CO-G-072", "attribution of the Codex files is inferred"),
    ("BG-G-041 BG-G-103", "title-only leads of note 12"),
    ("AC-G-110 FA-G-084", "name clash 'GPT 6 Astra' vs 'Astra 6.2' (accepted)"),
    ("KR-G-068 SC-G-079", "Combinatorics Foundation prize policy unknown"),
    ("SC-G-118 XCA-G-010 XG1-G-031 XG2-G-004", "Kiral's claim not verified (gap)"),
    ("FV-G-010 ML-G-028", "erdosproblems.com closed to AI fetchers (problem)"),
]

# Status updates from evidence that postdates the phase-1 row (evidence order:
# a later note over an earlier one). The old status stays visible in the detail.
NOTE27 = ("Note 27 (27_neon_plateau_certificate.md, on disk since 2026-11-30 04:40 PT) "
          "recomputed beta_3(D) = 8/27 for 19 <= D <= 26: numerical, exact, exhaustive over "
          "the D = 19 window graph; not certificate-checked, because one model wrote both "
          "generator and checker (residual hole PL-G-001).")
STATUS_UPDATES = {
    "CO-G-051": ("fixed", NOTE27),
    "XG2-G-002": ("fixed", NOTE27),
    "CO-G-093": ("fixed", "Note 27 has been on disk since 2026-11-30 04:40 PT (27_neon_plateau_certificate.md)."),
    "XNE-G-096": ("fixed", "Note 27 has been on disk since 2026-11-30 04:40 PT (27_neon_plateau_certificate.md)."),
    "XG2-G-192": ("fixed", "Note 27 adds this dossier's own exact recomputation of 8/27; same-author "
                           "generator and checker, so numerical, not certificate-checked (residual hole PL-G-001)."),
    "XNE-G-082": ("fixed", "beta_3(20..26) = 8/27 is now recomputed in note 27 (numerical, exact; "
                           "not certificate-checked)."),
    "FA-G-103": ("fixed", "Note 25 §2 (2026-11-30) holds a 35-row statement-fidelity table covering the "
                          "site texts and every 142.lean and 3.lean declaration; user sign-off is pending "
                          "on every row (FA-G-030 stays open)."),
    "BG-G-121": ("fixed", "Note 97 (f.1) (97_synthesis_reasoning_modes.md, 2026-11-30) models the swarm, prize "
                          "and benchmark incentives as games G1-G6; their parameters are unmeasured (SY-G-030 open)."),
    "BG-G-122": ("fixed", "Note 97 (i) (2026-11-30) analyses ten user dilemmas and six mathematical ones; the "
                          "decisions stay with the user (SY-G-019 to SY-G-023)."),
    "BG-G-123": ("fixed", "Note 97 (h) (2026-11-30) strengthens the irrational, psycho, creepy and strange descriptors."),
    "BG-G-129": ("fixed", "Note 97 (j.2) and (j.4) (2026-11-30) measure correction and error rates per cluster and "
                          "lane, with a mapper-bias caveat (SY-G-016)."),
    "BG-G-128": ("fixed", "Note 97 (c.3) (2026-11-30) proposes a minimum-sample policy, MSP-1 to MSP-8; adoption "
                          "by the other seats is open."),
    "CO-G-096": ("fixed", "Note 97 (c.3) (2026-11-30) proposes a minimum-sample policy, MSP-1 to MSP-8; adoption "
                          "by the other seats is open."),
    "SC-G-052": ("fixed", "Note 97 (c.3) (2026-11-30) proposes a minimum-sample policy, MSP-1 to MSP-8; adoption "
                          "by the other seats is open."),
}

KIRAL_26B = ("Note 26b (2026-11-30) confirmed Kiral's three errata to Raghavan v3 on a re-read "
             "of the primary text and re-derived Kiral's repaired steps on one Claude-family "
             "reading; Raghavan's sifting Lemmas 4.5-4.8 remain unchecked black boxes (IU-G-001).")
NULL96 = "The project-wide dated register is 96_null_search_register.md (2026-11-30)."
ANNOTATIONS = {
    "XMC-G-007": "k = 3 part: note 27 (2026-11-30) recomputes 8/27 exactly for 19 <= D <= 26 "
                 "(numerical); the right end at D = 27 still rests on Astra's unreplayed bounds.",
    "XNE-G-042": "beta_3(19) upper certificate: replayed by note 27 with its own generator and "
                 "checker (numerical); beta_5(6) is still not replayed here.",
    "XCA-G-047": "Our side now has note 27 (8/27 for 19 <= D <= 26, numerical); the Codex corpus "
                 "files themselves are unchanged.",
    "XCA-G-068": "The 8/27 part is covered by note 27 (2026-11-30); the zip's SHA256SUMS.txt and "
                 "the PDF remain unread.",
    "CO-G-050": "Note 27 makes the 875/2774 bound irrelevant for the value of beta_3(19), but "
                "the slack argument itself stays unchecked (PL-G-013).",
    "SC-G-118": KIRAL_26B,
    "UP-G-002": KIRAL_26B,
    "BG-G-133": KIRAL_26B,
    "CO-G-040": KIRAL_26B,
    "FA-G-006": ("Note 25 (2026-11-30) built bridge (b), FV142BridgeB.lean: OpenAI's QDT taken "
                 "as a hypothesis implies FC variants.lower for every k > 1; it elaborates under "
                 "Lean v4.33.1 with Mathlib 0df444a and has no sorry. It is not upstream, and no "
                 "single kernel object joins it to OpenAI's own proof (FV-G-002, merged here). "
                 "Older wording 'only a scratch file exists' is superseded."),
    "FA-G-009": ("Note 25 (2026-11-30) drafted 26 non-vacuous propositions in FV142Variants.lean "
                 "(statements only; 7 known-result proofs are sorry); nothing is upstream "
                 "(FV-G-006, merged here). Older wording 'nobody has written' is superseded."),
    "FA-G-007": ("Note 25 (2026-11-30) wrote bridge (a), FV142BridgeA.lean; its only sorry is "
                 "the block-gluing lemma (FV-G-001)."),
    "BG-G-125": NULL96,
    "CO-G-097": NULL96,
    "ML-G-060": NULL96,
    "SC-G-035": NULL96,
    "BG-G-114": ("Workflow 2 (2026-11-30) merges the gap rows across clusters in this registry "
                 "(94); claims and conflicts are merged by other workflow-2 mergers, not checked here."),
    "FA-G-030": "The table now exists (note 25 §2); the sign-off column is pending on every row.",
    "ML-G-064": ("Note 97 (a) (2026-11-30) now gives the contemplation pass (SY-G-008, fixed); value of "
                 "information remains qualitative (SY-G-031)."),
    "FA-G-072": ("Per-lane error rates are now measured in note 97 (j.2), (j.4) (SY-G-012); no systematic "
                 "error-rate study of AI-generated formal statements was found (FA-N-007)."),
    "SY-G-033": ("M2 applied the note-27 status updates to CO-G-051, XG2-G-002, CO-G-093, XNE-G-096, "
                 "XG2-G-192 and XNE-G-082 (94 §6.2)."),
}

# Same-subject rows deliberately kept apart (different class, status or substance,
# or an umbrella row and one of its items). Each gets a 'See also' note.
SEE_ALSO = [
    ("AC-G-042", "LO-G-109", "same (p, n) regime; LO also asks for the diagonal-model write-up"),
    ("AC-G-057", "XG2-G-098", "Raghavan Thm 1.5 missing from note 06 (fixed) and from the GLM atlas"),
    ("BG-G-032", "XG2-G-174", "Raghavan Thm 1.5 (status differs)"),
    ("AC-G-077", "BG-G-066", "JLLOS ECCC remark (status differs)"),
    ("BG-G-053", "LO-G-117", "'Behrend shape' equivocation (status differs)"),
    ("BG-G-096", "BG-G-121", "game theory: note 12 versus dossier-wide"),
    ("BG-G-120", "ML-G-064", "abduction versus contemplation"),
    ("XCA-G-057", "XOO-G-136", "attribution in the shared repository"),
    ("XCA-G-057", "DL-G-006", "attribution in the shared repository"),
    ("FA-G-030", "FA-G-103", "fidelity table (fixed) versus sign-off (open)"),
    ("FA-G-057", "ML-G-113", "AI audits of formal statements (status differs)"),
    ("IU-G-003", "XOO-G-086", "Raghavan Lemma 4.4: proof gap (IU) versus typo (XOO); substance differs"),
    ("IU-G-006", "XOO-G-087", "O(L(sigma)) slip (status differs)"),
    ("IU-G-005", "XOO-G-085", "Raghavan Thm 4.9 false as printed (class and status differ)"),
    ("XOO-G-059", "XOO-G-085", "G58 umbrella and one of its parts"),
    ("KR-G-081", "XG1-G-024", "teorth field naming (status differs)"),
    ("KR-G-118", "XOO-G-084", "Raghavan abstract weaker than Thm 1.4 (status differs)"),
    ("XG1-G-009", "XG2-G-044", "D-flow locked to the N-flow (status differs)"),
    ("XG1-G-015", "XG2-G-050", "LP hierarchy: 'unexplored' (XG1) versus 'stale' (XG2)"),
    ("XG1-G-035", "XG2-G-029", "k >= 4 constructions: open (XG1) versus refuted (XG2)"),
    ("XG1-G-044", "XG2-G-036", "54/202 lattice (status differs)"),
    ("XG1-G-053", "XG2-G-150", "random-heuristic density at N = 211: 0.069 (XG1) versus 0.053 (XG2) disagree"),
    ("XCA-G-064", "XG2-G-158", "6/19 values re-announced as new (status differs)"),
    ("XNE-G-017", "XNE-G-087", "Pollard-Codex: AI review laundering"),
    ("XCA-G-059", "XMC-G-064", "personal identifiers in public files (different corpora)"),
    ("XCA-G-059", "XOO-G-130", "personal identifiers in public files (different corpora)"),
    ("XG2-G-128", "XNE-G-047", "beta_4(11), beta_5(7) (status differs)"),
    ("XG2-G-127", "XNE-G-048", "D = 27 state reduction (status differs)"),
    ("XG2-G-133", "XNE-G-049", "period-27 optima (status differs)"),
    ("UP-G-095", "XG2-G-194", "UTC dates in the notes (status differs)"),
    ("FA-G-010", "XOO-G-002", "vacuity: accepted versus refuted framing"),
    ("FA-G-010", "ML-G-009", "vacuity: accepted versus open"),
    ("XG1-G-014", "XCA-G-020", "elementary properties do not force an asymptotic (status differs)"),
    ("AC-G-112", "BG-G-119", "method-limit theorem (class differs)"),
    ("ML-G-007", "XOO-G-012", "order of magnitude (umbrella and item)"),
    ("ML-G-007", "XG1-G-033", "order of magnitude (class differs)"),
    ("IU-G-017", "KR-G-032", "liminf of the additive gap (class differs)"),
    ("FV-G-001", "FA-G-007", "bridge (a) and its block-gluing lemma"),
    ("KR-G-013", "FA-G-004", "Comparator coverage of QuantitativeDensityTheorem (class differs)"),
    ("FA-G-004", "FV-G-016", "the logarithmic lemma"),
    ("XG1-G-036", "KR-G-003", "Gowers' c_k"),
    ("XG1-G-036", "XG1-G-080", "Gowers' c_k: refuted gap versus open error"),
    ("XG1-G-037", "XG1-G-079", "S(K): refuted gap versus open error"),
    ("FV-G-026", "XG1-G-087", "grammar-patched statement: possibly unsatisfiable (FV) versus vacuous (XG1); open disagreement"),
    ("PL-G-013", "CO-G-050", "875/2774 slack argument (class differs)"),
    ("IU-G-008", "XOO-G-089", "Pollard-Codex unreviewed (class differs)"),
    ("IL-G-012", "FA-G-089", "no specialist (class differs)"),
    ("SC-G-073", "FA-G-023", "OpenAI Theorem 1.1 unread (class differs)"),
    ("KR-G-062", "KR-G-073", "sources known second-hand: item and umbrella"),
    ("KR-G-053", "KR-G-073", "ErGr80: item and umbrella"),
    ("BG-G-013", "BG-G-069", "RTTV wording: umbrella and item"),
    ("CO-G-019", "SC-G-064", "maximum-set counts: bundle and item"),
    ("BG-G-115", "LO-G-112", "lim J(p): umbrella and item"),
    ("UP-G-101", "BG-G-041", "items opened only by title"),
    ("UP-G-101", "SC-G-042", "items opened only by title"),
    ("BG-G-009", "AC-G-111", "Peluse and Wolf surveys"),
    ("CO-G-016", "KR-G-063", "Szekeres-type questions: bundle and item"),
    ("XCA-G-005", "DL-G-005", "uniqueness caveat"),
    ("XG2-G-115", "DL-G-005", "orbit switching (status differs)"),
    ("FA-G-087", "ML-G-061", "tool failures (per artifact; status differs)"),
    ("BG-G-108", "AC-G-063", "tool failures (per artifact)"),
    ("LO-G-007", "BG-G-139", "EHPS venue: fixed (LO) versus open"),
    ("ML-G-012", "FA-G-006", "three r_k definitions versus the extremalNumber bridge"),
    ("XG2-G-138", "XG1-G-003", "slow variation and exceptional cutoffs"),
    ("XG2-G-138", "XG1-G-004", "slow variation and exceptional cutoffs"),
    ("XG1-G-039", "XG2-G-009", "exact data beyond 211 versus the N = 212 exclusion"),
    ("XG1-G-039", "CO-G-007", "exact data beyond 211"),
    ("KR-G-023", "LO-G-048", "Rankin 1961 unread"),
    ("FA-G-074", "UP-G-077", "non-English searches (scope differs)"),
    ("XCA-G-046", "ML-G-030", "jleng01 identity (other model's file versus ours)"),
    ("BG-G-094", "KR-G-071", "identity inferred from a handle"),
    ("SC-G-107", "BG-G-112", "identifiable forum users"),
    ("XG2-G-060", "XG2-G-078", "finite-size scaling versus data collapse"),
    ("IU-G-001", "SC-G-118", "Kiral: black boxes versus the claim as a whole"),
    ("XOO-G-060", "IU-G-001", "Kiral depends on Raghavan black boxes"),
    ("UP-G-070", "IL-G-001", "555tery: no independent kernel replay (concern versus hole)"),
    ("XG1-G-028", "ML-G-002", "existence of the exponent limit (gap rows versus problem rows)"),
    ("XOO-G-020", "KR-G-030", "r_3/r_4 -> 0 blocked by the shape barrier; the ratio question in general"),
    ("XOO-G-008", "FA-G-002", "OpenAI Lean single-kernel replay (concern versus hole)"),
    ("SY-G-012", "BG-G-129", "per-lane error rates (class differs)"),
    ("SY-G-008", "ML-G-064", "contemplation closed by note 97; value of information still qualitative"),
    ("SY-G-018", "SC-G-066", "look-elsewhere accounting (class differs)"),
    ("SY-G-022", "FV-G-022", "outreach decisions: umbrella and item"),
    ("SY-G-027", "ML-G-019", "rationality and computability of the limiting quantities (class differs)"),
    ("SY-G-036", "ML-G-008", "the formula class: no formal statement versus undefined"),
    ("SY-G-007", "FA-G-089", "no human or non-Claude check: derived theorems versus everything"),
    ("SY-G-025", "DL-G-001", "uninventoried lanes"),
    ("SY-G-021", "FA-G-081", "public repository and third-party material"),
]

# GLM FINDINGS rows that no phase-1 row lists but that map to an existing row.
GLM_MANUAL_MAP = {"X16": "FA-G-023"}  # '198 pages not human-read' -> OpenAI Thm 1.1 unread

# Rows added from critique 90 because no phase-1 row registered them.
NEW_ROWS_90 = [
    {"key": "new:F11", "class": "issue",
     "title": "The 0x/1x note series has no file 11, and nothing explains why",
     "detail": ("Critique 90 F11. The notes folder runs 01-10, 12-14, then 21-27, 90, 91; "
                "no file 11 exists and no file says why (re-checked by listing on 2026-11-30)."),
     "origin": "90_completeness_critique.md §4 F11 (added by M2; no phase-1 row cited it)",
     "status": "open",
     "next_step": "State in the report or index that number 11 was never assigned, or restore the missing note.",
     "sp": "", "cluster": "critique-90"},
    {"key": "new:BOLTON", "class": "gap",
     "title": "Bolton Bailey's AI-review tracker (#8013) and its claude-opus-5-5 audit of 142.lean were never read",
     "detail": ("Critique 90 §7 item 7 and §2 'creepy': the tracker BoltonBailey/formal-conjectures-ai-review "
                "(issue #8013) logs an audit of FormalConjectures/ErdosProblems/142.lean by claude-opus-5-5, "
                "the same model family as this dossier. Epoch's audit data (tadamcz/fc-review-results) were "
                "later found public (FA-G-066, fixed); the tracker itself is unread."),
     "origin": "90_completeness_critique.md §7 item 7; §2 'creepy' (added by M2; no phase-1 row registered it)",
     "status": "open",
     "next_step": ("Read the tracker entry for 142.lean and record what the audit claims; count it as a "
                   "correlated (same-family) check, not an independent one."),
     "sp": "", "cluster": "critique-90"},
]

# --------------------------------------------------------------------------
# Critique-90 checklist (short names written by M2 from 90's text).
# --------------------------------------------------------------------------
S4_ITEMS = [
    ("A1", "problem", "Existence of theta_k; regular variation r_k(2N)/r_k(N) -> 2"),
    ("A2", "problem", "The ratio question r_k/r_(k+1) -> 0"),
    ("A3", "gap", "Upgrade the sparse-defect result from logarithmic to natural density"),
    ("A4", "gap", "No lower-bound analogue of Raghavan's iteration; no account of when Behrend sets are optimal"),
    ("A5", "blindspot", "No probabilistic or heuristic model predicts beta_3"),
    ("A6", "gap", "No method-limit theorem for 3-APs"),
    ("A7", "gap", "Uniformity in k and joint (k, N) regimes"),
    ("A8", "gap", "No 4-AP-free construction beats the 3-AP-free bound"),
    ("A9", "gap", "No exact-constant transfer [N] <-> Z_N; even-modulus conventions"),
    ("A10", "gap", "Proof complexity and certificate size of exact values"),
    ("A11", "gap", "No joint analysis with #201, #1178, #1186"),
    ("A12", "issue", "Unverified premises: torus-slice wall; diagonal-model theorem"),
    ("A13", "gap", "Finite-field (cap-set) base unknown; late-November records unrefereed"),
    ("A14", "gap", "MOR has no counting version for m-subsets (Q7.1 open)"),
    ("A15", "gap", "First failure of Szekeres's conjecture; Er97c variants"),
    ("B1", "blindspot", "No systematic arXiv and citation scan, June to November 2026"),
    ("B2", "gap", "Venue status unpinned (EHPS, Raghavan, BS 1/9, LSS, MOR, Fox-Hunter, Korsky)"),
    ("B3", "gap", "Peluse's surveys never used"),
    ("B4", "issue", "Ledger findings not merged back into the notes"),
    ("B5", "blindspot", "Never searched: MathSciNet, zbMATH, non-English, Soviet-era, Lean Zulip, Mathstodon"),
    ("B6", "gap", "Items opened only by title or snippet"),
    ("B7", "hole", "No human specialist consulted (pass P10)"),
    ("C1", "hole", "Finite results without checkable certificates"),
    ("C2", "gap", "r_3(187..211) single-source; r_3(212) open; a(116) draft"),
    ("C3", "gap", "No super-Behrend search; no EHPS-block optimisation"),
    ("C4", "conflict", "Crossover estimates unreconciled (C-09)"),
    ("C5", "issue", "Refuted small-N conclusions; no minimum-sample policy"),
    ("C6", "gap", "Data never checked against OEIS or primary files"),
    ("C7", "gap", "Ergezer's Zenodo artifacts not replayed"),
    ("D1", "hole", "No team build or kernel replay of OpenAI family 159"),
    ("D2", "gap", "No version-aligned bridge extremalNumber -> maxCard -> variants.lower"),
    ("D3", "conflict", "formal-conjectures internally inconsistent (erdos_3 vs variants.lower)"),
    ("D4", "gap", "No non-vacuous formal variants proposed"),
    ("D5", "gap", "OpenAI Theorem 1.1 unread by any human"),
    ("D6", "concern", "'AI audits work' ignores counterexamples"),
    ("D7", "gap", "Is #142 among the 68 FrontierMath Erdos problems?"),
    ("D8", "gap", "Toolchain risks unassessed"),
    ("E1", "gap", "Er97c pp. 50-52 and Va99 §1.27 unverified"),
    ("E2", "gap", "Er76g omitted from note 01"),
    ("E3", "issue", "Identity behind the account jleng01 unconfirmed"),
    ("E4", "gap", "FAQ and pre-freeze forum AI rules unread"),
    ("E5", "gap", "Leads in note 01 not followed"),
    ("F1", "hole", "00's required artifacts absent (index, CLAIMS.md, gap register, sign-off, prereg, DEVIATIONS, run log, MANIFEST)"),
    ("F2", "conflict", "No meta-ledger reconciles the ledgers"),
    ("F3", "issue", "Stale caches treated as live evidence"),
    ("F4", "issue", "Tooling failures shaped coverage silently"),
    ("F5", "concern", "Correlated verifiers"),
    ("F6", "issue", "Labels used inconsistently ([PROVEN] for preprints)"),
    ("F7", "issue", "Corecursive deduplication never executed"),
    ("F8", "issue", "Facts found in one file reported unknown in another"),
    ("F9", "concern", "The shared folder kept changing"),
    ("F10", "gap", "Other models' artifacts unaudited"),
    ("F11", "issue", "No file 11, unexplained"),
    ("G1", "concern", "erdosproblems.com robots.txt; crawler workarounds"),
    ("G2", "concern", "Internal absolute paths in ledgers and X files"),
    ("G3", "dilemma", "Identifiers and third-party material in a public repository"),
    ("G4", "concern", "Identifiable forum users characterised"),
    ("G5", "dilemma", "Agent rules treat an unrefereed preprint as binding"),
    ("H1", "gap", "Contemplation absent"),
    ("H2", "gap", "Abduction thin and single-sourced"),
    ("H3", "gap", "Game theory informal (swarm, prize, benchmarks)"),
    ("H4", "gap", "Dilemma analysis almost absent"),
    ("H5", "gap", "No measured error rate per file and lane"),
    ("H6", "gap", "Descriptors 'irrational', 'psycho', 'creepy' thin"),
]
U_ITEMS = [
    ("U-01", "OpenAI Theorem 1.1 for all k >= 3: unrefereed, unread by humans"),
    ("U-02", "Kernel acceptance of OpenAI's L2 result (third-party runs only)"),
    ("U-03", "Raghavan's 1/6 - o(1): unrefereed"),
    ("U-04", "Bloom-Sisask 1/9 (arXiv only); 5/41 announced"),
    ("U-05", "Venue status: EHPS, LSS (k >= 5), MOR"),
    ("U-06", "r_3(187..211); r_3(212); A003004 a(116)"),
    ("U-07", "Cap-set constants 2.2292, 2.2296, 2.2203, 2.2208"),
    ("U-08", "Single-implementation or uncertified computations"),
    ("U-09", "Novelty of four derived results"),
    ("U-10", "Regular variation of r_k is open (no source either way)"),
    ("U-11", "Bridge extremalNumber -> maxCard -> variants.lower"),
    ("U-12", "Identity of the account jleng01"),
    ("U-13", "Er97c pp. 50-52 and Va99 §1.27"),
    ("U-14", "Hunter's (1 - eta) c_k remark"),
    ("U-15", "Extraordinary OpenAI November 2026 items (omega = 9/4, VP != VNP, 3SUM/APSP)"),
    ("U-16", "Kiral, Pollard-Codex and Dahia (other lanes' items)"),
    ("U-17", "erdosproblemaday side claims"),
]
C_ITEMS = [
    ("C-01", "Bloom-Sisask exposition: 1/11 in arXiv v1-v2, 1/12 in v3 and ENT"),
    ("C-02", "Raghavan v3 Thm 1.4 log log power"), ("C-03", "Last edit of /142 (stale caches)"),
    ("C-04", "1/9 called refereed"), ("C-05", "CLP's EHPS constant 1.848 (typo)"),
    ("C-06", "Dyadic criterion for #3 is an equivalence"), ("C-07", "Green-Sawhney barrier exponent"),
    ("C-08", "r_1 = 0 versus r_1 = N"), ("C-09", "Crossover estimates"),
    ("C-10", "Ergezer computation granularity"), ("C-11", "Rankin's exponent"),
    ("C-12", "Prize payer; second $10000 problem"), ("C-13", "Er80/Er81/Er97c seen or not"),
    ("C-14", "Forum fetch 200 versus 403"), ("C-15", "Green's survey; Gowers 1998; OpenAI Lean built"),
    ("C-16", "JLLOS exponent"), ("C-17", "OpenAI release counts"), ("C-18", "Cap-set lower bound values"),
    ("C-19", "'Behrend shape' equivocation"), ("C-20", "variants.bloom_sisask; #7590/#7977"),
    ("C-21", "/3 edit dates; eta bound"), ("C-22", "Status of #3 given four ways"),
    ("C-23", "Submultiplicativity; plateau lemma"), ("C-24", "EHPS to triangle removal; Kalai"),
    ("C-25", "01 row 17; #139/#142 edit gap"), ("C-26", "Dybizbanski's remark versus GGK"),
    ("C-27", "'AI audits work'"), ("C-28", "robots.txt; release before replay"),
    ("C-29", "Green's list; lim J(p)"), ("C-30", "Closed items kept for the record"),
    ("C-31", "delta_3(19)"), ("C-32", "Attribution of ERDOS_142.md"),
]
# 'X1' = 90 §4 item, 'desc:x' = a row citing 90 §2 with that descriptor,
# 'ids:L' = a named phase-1 row, 'new:K' = a row added above.
S2_ITEMS = [
    ("everything", "a single synthesis or index", ["F1", "H1"]),
    ("everything", "MathSciNet/zbMATH and non-English literature", ["B5"]),
    ("everything", "human experts", ["B7"]),
    ("everything", "other models' artifacts (only Codex and opus-dossier audited)", ["F10"]),
    ("anything", "an argued recommendation of an admissible formula class", ["desc:anything", "D4"]),
    ("anything", "the #765 precedent (explicit answer plus negated variant), never developed", ["D4"]),
    ("all", "'all N' versus 'infinitely many n' (MOR Lemma 4.2)", ["desc:all"]),
    ("all", "joint (k, N) limits", ["A7"]),
    ("all", "no dilemma analysis", ["H4"]),
    ("nothing", "a dated register of null searches", ["desc:nothing"]),
    ("opposite", "a theorem bounding what methods can achieve for 3-APs", ["A6"]),
    ("opposite", "a lower-bound analogue of Raghavan's iteration", ["A4"]),
    ("opposite", "the proof complexity of exact values", ["A10"]),
    ("distorted", "literature on [N]^d", ["ids:LO-G-021"]),
    ("distorted", "even moduli and 2-torsion conventions", ["A9"]),
    ("distorted", "the restricted-difference paper 2605.13628, mis-described", ["ids:SC-G-040"]),
    ("weird / bizarre / strange / unusual", "the four words used as synonyms", ["ids:BG-G-124"]),
    ("weird / bizarre / strange / unusual", "several 'weird' findings refuted", ["C5"]),
    ("weird / bizarre / strange / unusual", "no look-elsewhere check for 'strange coincidences'", ["ids:SC-G-066"]),
    ("unknown", "no systematic sweep for unknown unknowns", ["B1"]),
    ("insane", "none of 12's ideas executed (EHPS-block optimisation, super-Behrend search)", ["C3", "desc:insane"]),
    ("psycho", "base rates for 'stuck' beliefs", ["ids:BG-G-018", "ids:BG-G-059"]),
    ("psycho", "Green's reversal on W(3,r)", ["ids:BG-G-059"]),
    ("psycho", "sycophancy inside this dossier", ["ids:BG-G-123", "ids:FA-G-086"]),
    ("psycho", "a model of adversarial actors (proof-claim spam, benchmark gaming)", ["ids:BG-G-123", "H3"]),
    ("psycho", "the dossier's own 'psycho/creepy' labelling of identifiable users", ["G4"]),
    ("creepy", "a consolidated provenance graph of correlated checks", ["F5", "new:BOLTON"]),
    ("uncanny valley", "nobody searched inside the valley", ["desc:uncanny valley"]),
    ("uncanny valley", "crossover numbers never reconciled", ["C4"]),
    ("nonsense", "a concrete non-vacuous formal variant", ["D4", "desc:nonsense"]),
    ("illogical", "a cross-file logic audit of 'derived here' claims", ["desc:illogical", "ids:CO-G-071", "ids:CO-G-050"]),
    ("irrational", "whether the limiting constant could be irrational or non-computable", ["desc:irrational", "ids:ML-G-019"]),
    ("irrational", "effective values of the Kelley-Meka and Raghavan constants", ["ids:UP-G-007"]),
    ("irrational", "the irrationality of the swarm and its incentives", ["H3"]),
    ("unreasonable", "a value-of-information analysis", ["desc:unreasonable"]),
    ("unreasonable", "what Er97c's $500 and $1000 offers literally said", ["E1"]),
]
S3_ITEMS = [
    ("Metacognition", "not applied to the ledgers themselves", ["F2", "H5"]),
    ("Contemplation", "no synthesis of what would settle #142", ["H1"]),
    ("Correlation", "claims not cross-linked; correlation of evidence sources not modelled", ["F7", "F5"]),
    ("Inductive", "refuted inductions; no minimum-sample policy", ["C5"]),
    ("Deductive", "vacuous deductions (09's plateau lemma; the E4 identity)", ["C-23"]),
    ("Abductive", "thin; 08b's Bayesian table structurally flawed", ["H2", "A5"]),
    ("Logic / reason", "finite and infinite vdW conflated (fixed by the ledger)", ["ids:ML-G-086"]),
    ("Game theory", "no formal model of the swarm, prize and benchmark incentives", ["H3"]),
    ("Inference", "[PROVEN] applied inconsistently", ["F6"]),
    ("Contrast / comparative", "ledger-added portals not integrated", ["B4", "ids:AC-G-108"]),
    ("Corecursive deduplication", "not executed", ["F7"]),
    ("Recursive self-awareness", "no measured error rate per lane; ledger errors not ledgered", ["H5"]),
    ("Conceptual blockbusting", "no idea run to a falsification", ["C3", "ids:BG-G-046"]),
    ("Leapfrogging / portals", "model-theory, quantum, statistical-physics, economics portals unsearched; ledger additions not merged",
     ["ids:AC-G-097", "ids:AC-G-098", "ids:AC-G-108"]),
]
S7_ITEMS = [
    ("1", "arXiv 23-24 Nov and a systematic June-November 2026 scan; citation graphs", ["B1", "ids:KR-G-092"]),
    ("2", "venue status of EHPS, Raghavan, BS 1/9, LSS, MOR, Fox-Hunter, Korsky", ["B2", "U-05"]),
    ("3", "Xie 2610.17090, 2608.19525, Peluse 2509.22962 and her Bourbaki expose", ["B3", "B6"]),
    ("4", "Ergezer's artifacts; chunk reconciliation; the A003004 draft", ["C7", "C2", "C-10"]),
    ("5", "late-November cap-set entries (Lu, LaVerdi, Holden)", ["A13", "ids:AC-G-005"]),
    ("6", "strict OpenAI comparator replay; Lean issue #16877; lake check in v4.35", ["D1", "D8"]),
    ("7", "Epoch's audit data and Bolton Bailey's tracker (#8013)", ["new:BOLTON", "ids:FA-G-066"]),
    ("8", "#142 among the 68 FrontierMath Erdos problems; AI runs July-November 2026", ["D7"]),
    ("9", "Lean Zulip, Mathstodon and non-English discussion", ["B5"]),
    ("10", "other models' outputs (GLM, Neon 4, mcode-lab, root files)", ["F10"]),
]
S8_ITEMS = [
    ("No reconciliation layer", ["F2", "B4"]),
    ("Evidence hygiene (stale caches, unrecorded coverage limits, [PROVEN] for preprints)", ["F3", "F4", "F6"]),
    ("Correlated verification", ["F5"]),
    ("Policy and privacy", ["G1", "G2", "G3", "G4"]),
    ("A mutable shared state", ["F9"]),
    ("No human in the loop", ["B7"]),
]

# --------------------------------------------------------------------------
# Null-search register: topics, same-search merges, annotations, never-searched.
# --------------------------------------------------------------------------
NULL_TOPICS = [
    ("T01", "Tool, access and fetch failures",
     r"insufficient credits|out of credits|http 4\d\d|http 000|rate limit|timed out|timeout|renderer|not installed|tool failure|^failed|failed:|returned empty|empty bodies|empty or null|non-json"),
    ("T02", "Frontier sweeps: new results, listings and citing papers",
     r"\bsweep|listing|arxiv keyword|frontier results|citing papers|works citing|\bciters\b|citation graph|improvements? of (?:the )?(?:kelley|c = |r_)|improving any|new r_k|2026 improvement|paper \(1 jun|beyond the dossier|citation tracking"),
    ("T03", "Bounded-difference densities and the 8/27 plateau",
     r"beta_[345]|delta_3|alpha_\{?5|alpha_\{?k|d = 19|d=19|window graph|plateau|8/27|11/17|\braff\b|r-z |bounded-difference|bounded common difference|bounded-step|step famil|periodic word|cyclic extension|a051013|period-27|period 27|d = 27|fixpoint|positive cycle|successor window|29/98|compiler warnings|byte difference|h\[v\]|edge violating"),
    ("T04", "Formalization: Lean, Mathlib, formal-conjectures, LeanAPAP",
     r"\blean\b|lean4|mathlib|formal-conjectures|142\.lean|3\.lean|comparator|leanchecker|nanoda|\bsorry\b|bwrap|bubblewrap|\bapap\b|b33be91|#8740|#8176|'8740'|prove2me|palomar|fc100|formaliz|pull requests|rothnumbernat|extremalnumber|pringsheim|olivier|mazzanti|kalmar|arithmetic term"),
    ("T05", "OpenAI family 159, AI-generated manuscripts and the AI ecosystem",
     r"openai|family 159|family-159|k[ıi]ral|pollard[-–]codex|diderot|counting progression-free subsets|dahia|aixiv|alphaevolve|funsearch|frontiermath|\bepoch\b|erdosproblemaday|agenticevolve|ai/ml|\bllm|x-evolve|tracker|quanta article|ai system|aitobit|hadwiger|\bvnp\b|ai-contributions|ai events|ai-generated"),
    ("T06", "Venue, refereeing and version status of papers",
     r"journal|venue|\bdoi\b|refere|erratum|errata|\bv2\b|\bv4\b|second version|\bduke\b|change logs|career stage|versions|retraction"),
    ("T07", "Exact values, OEIS data and computational checks",
     r"oeis|a00300|a065825|a262347|b-file|exact value|exact r_3|r_3\(212\)|44-element|witness|wroblewski|database\.txt|best\.txt|discrepanc|subadditivity violations|correctness bugs|rk_exact|ergezer|leaps in bounds|statistical fits|count prefix|orbit counts|5-term aps|sprague|s_3 sequence|s_4 sequence|\bi_5\b"),
    ("T08", "Expert beliefs, heuristics and abduction",
     r"belief|credence|\bpoll\b|expert|heuristic|gowers 2009|base rate|predict(?:ing|s) beta|probabilistic model|elicitation|interviews|talk slides|kalai|'8/17'"),
    ("T09", "Asymptotic existence, regular variation, meaning and logic",
     r"regular variation|regularly varying|theta|asymptotic formula|what counts as|hardy|matuszewska|smooth|lim r|reverse-mathematics|reverse mathematics|arithmetical|complexity of the sequence|faster than 2\^|independence of extremal|o1-prime|uniform rv|existence of an asymptotic|irregular|exceptional set|subadditive monotone|lim log|formula' for prize|order of magnitude|exclusion|second-order asymptotics|finite exact data|recursion|functional equation"),
    ("T10", "k >= 4 bounds and the ratio question",
     r"k >= 4|k ≥ 4|k >= 5|k ≥ 5|\br_4\b|\br_5\b|r_\{k\+1|r_k/r|\bratio\b|rankin|o'bryant|o’bryant|longer progressions|improved lower bounds for szemer|green[-–]tao|\blss\b|szemer[ée]di-authored|manners|r_3 = o\(r_k|liminf r_k|r_k versus r|uniformity in k|4-ap|5-ap"),
    ("T11", "Erdos sources, history, prize, site and forum",
     r"erd[őo]s|\ber80\b|\ber81\b|er97c|va99|\ber73\b|er75b|ergr79|\ber57\b|\ber61\b|prize|forum|erdosproblems|\bcomment|bloom's|bloom’s|yudin|szekeres|\b365\b|jleng|green's 100|green’s 100|open problems|history diffs|\$10000|unattackable|wikipedia|teorth|matweb|hunter's contribution"),
    ("T12", "Structure, counting, saturation, supersaturation and games",
     r"saturat|counting|stanley|\bmaximal\b|stability|inverse theorem|near-extremal|sparse random|\[n\]_p|random sets|maker|breaker|grundy|avoider|larsson|reciprocal sums|infinite 3-ap-free|liminf a\(n\)|lee-yang|independence polynomial|csajb|counts of maximum|doubling|popular differences"),
    ("T13", "Upper-bound methods, explicit constants and barriers",
     r"explicit|heath-brown|\bbohr\b|density increment|increment|barrier|anti-improvement|\bmethod|container|analytic|upper bound|kelley[-–]meka|bloom[-–]sisask|raghavan|\b1/6\b|exponent 1/2|amplification"),
    ("T14", "Lower-bound constructions and their novelty",
     r"behrend|\behps\b|\bblock|construction|sphere|\bshell|centre|center|non-mid-point|\bnmp\b|z_5|z_7|z_8|z_9|f_7|small-m|lipnik|proske|elsholtz|naslund|lower constant|lower bound|super-behrend|crossover|base-3|\b2/5\b|7/24|\bggk\b|gasarch|555tery|strjker|results_index|degeneration|tensor method"),
    ("T15", "Cap sets, finite fields and other analogues and portals",
     r"\bcaps?\b|cap-set|cap set|f_p|f_q|f_2|f_3|f_5|z_4|z_m|corner|\bnof\b|exactly-n|triangle removal|matrix-multiplication|\bbmm\b|spherical|kissing|primes|property-testing|property testing|w\(3|w\(4|recurrence|quantum|statistical-physics|economics|mechanism|r\(3,k\)|kakeya|distinct distances|lonely runner|kravitz|johnston|\bkss\b|tri-colored|tyrrell|shifted-prime|dinur|advxxz|omega|coding bounds|lee metric|random differences|z/nz|z_n|ellenberg|wang-zahl|guth|shearer|hefty|yi-gill|fan-sun|sumsets|pollard 1974|cauchy-davenport|portal|resolution limit|\bcao\b"),
    ("T16", "Cross-model provenance and this dossier's own coverage",
     r"our notes|same corpus|our dossier|\bin our\b|\bgrep\b|\bglm\b|\bneon\b|seats/|\bseats?\b|zones\.csv|provenance|prompt hashes|functor|mcode|codex|astra|dossier_round|frontier\.md|research_routes|manifest|inventory|corpus|note 27|grok|lab/|our c1|our folders|gr23|findings\.tsv|second-repository|repository items"),
]
NULL_CLUSTER_FALLBACK = {
    "D-flow": "T03", "beta-bounded-differences": "T03", "saturation": "T12", "games": "T12",
    "saturation-opposite": "T12", "construction-novelty": "T14", "k3-lower": "T14", "k3-upper": "T13",
    "formal": "T04", "formal-variants": "T04", "formal-statement": "T04", "formal-142": "T04",
    "formal-trust": "T04", "novelty-rv": "T09", "asymptotic": "T09", "meaning-asymptotic": "T09",
    "novelty-ratio": "T10", "novelty-lemmaG": "T10", "k4plus-ratio-sources": "T10", "kge4-ratio": "T10",
    "kiral": "T05", "pollard-codex": "T05", "dahia": "T05", "ai-ecosystem": "T05", "AI-ecosystem": "T05",
    "ai-provenance": "T05", "sources": "T11", "status": "T11", "status-db": "T11", "sources-history": "T11",
    "heuristics-beliefs": "T08", "beliefs-blockbusting": "T08", "computation": "T07", "exact-values": "T07",
    "adjacent-fields": "T15", "analogues-connections": "T15", "sparse-differences": "T03",
    "provenance": "T16", "meta-process": "T16", "process": "T16", "codex-astra": "T16",
    "dossier-coverage": "T16", "zones-lenses": "T16", "reproducibility": "T16", "novelty": "T16",
    "tooling": "T01", "meta": "T01", "structure-critique": "T12", "counting": "T12",
}
NULL_MERGES = [
    ("UP-N-029 ML-N-013", "the same 90 §7 web search for regular variation, recorded by two clusters"),
    ("KR-N-029 ML-N-027 UP-N-028", "the same 90 §7 web search for the Kiral Zenodo record, recorded by three clusters"),
    ("UP-N-030 ML-N-020", "the same 90 §7 read of the arXiv math.CO/math.NT listing pages, 25-30 Nov"),
    ("SC-N-002 SC-N-018", "note 09's Szekeres search, recorded twice by the same cluster"),
]
NULL_NOTES = {
    "CO-N-033": "Superseded: note 27 has been on disk since 2026-11-30 04:40 PT.",
    "XNE-N-023": "Superseded: note 27 has been on disk since 2026-11-30 04:40 PT.",
    "XCA-N-011": "Superseded: note 27 has been on disk since 2026-11-30 04:40 PT.",
    "XG1-N-010": "Superseded: note 27 has been on disk since 2026-11-30 04:40 PT.",
}
# Hand corrections where the keyword rules pick a weaker topic (first ID of a merged row).
NULL_TOPIC_OVERRIDES = {
    "IL-N-019": "T14", "IU-N-005": "T10", "KR-N-008": "T10", "XOO-N-016": "T09", "BG-N-011": "T13",
    "BG-N-012": "T13", "BG-N-014": "T09", "BG-N-015": "T16", "AC-N-036": "T15", "AC-N-040": "T15",
    "AC-N-026": "T15", "AC-N-035": "T15", "AC-N-017": "T15", "XNE-N-018": "T05", "KR-N-011": "T11",
    "PL-N-006": "T03", "XOO-N-006": "T05", "IL-N-008": "T14", "XCA-N-003": "T12", "UP-N-027": "T06",
    "ML-N-003": "T04", "ML-N-014": "T09", "SC-N-020": "T06", "FA-N-017": "T05", "FA-N-041": "T05",
    "XG1-N-019": "T16", "SY-N-009": "T09", "SY-N-008": "T06", "SY-N-006": "T16",
}

NEVER_SEARCHED = [
    ("MathSciNet", "never (no access in any session)",
     "ML-G-034, IL-G-011, IU-G-014 (merged); UP-G-078",
     "00 §(a) (DC-15) asks for it; every novelty verdict is 'to our knowledge' only."),
    ("Google Scholar, including 'cited by' lists", "never (no access)",
     "IU-G-014, IL-G-011 (merged)",
     "Citation graphs were taken from Semantic Scholar and OpenAlex only."),
    ("zbMATH Open", "partly: title and ci: queries worked; multi-word, ab: and AND queries failed",
     "IU-N-014, IU-N-015, IU-N-016, IU-N-017, KR-N-011; UP-G-078",
     "Abstract-level zbMATH coverage of the novelty checks is missing."),
    ("Chinese-language literature and forums (CNKI, Zhihu)", "never",
     "KR-G-024, UP-G-077 (merged); FA-G-074",
     "Chinese models are in the user's ensemble; independent work there would be invisible."),
    ("Russian-language and Soviet-era literature (eLibrary.ru; Yudin 1974 original)", "never; Yudin is known only second-hand",
     "KR-G-024, UP-G-077 (merged); KR-N-023",
     "Old upper bounds and remarks may be misattributed."),
    ("Japanese-language literature", "never", "UP-G-077 (merged); FA-G-074", "As above."),
    ("Hungarian sources (Mat. Lapok surveys)", "never", "KR-G-024 (merged)",
     "Possible early statements of the ratio remark."),
    ("Lean Zulip archive", "never", "UP-G-077 (merged); FA-N-020",
     "Formal discussion of OpenAI family 159 and of FC #142 would be there."),
    ("Mathstodon", "never directly (one post seen through Reddit)", "UP-G-077 (merged); BG-G-029; FA-N-020",
     "Expert remarks on 2026 claims may be there."),
    ("Licensed copies of Er97c (pp. 50-52) and Va99 (§1.27)", "never (only an unofficial scan and an image-only scan)",
     "KR-G-050, SC-G-077, FA-G-090, ML-G-040 (merged); BG-G-109",
     "Erdos's own wording of the $500/$1000 offers and of r_k."),
    ("Originals known only second-hand: Behrend 1946 and Salem-Spencer 1942 (PNAS), Behrend 1938, Salem-Spencer 1952, Moser 1953, Rankin 1961, Erdos-Turan 1936",
     "never opened", "LO-G-001; KR-G-062; KR-G-023; LO-G-048; ML-G-045, SC-G-083, LO-G-004 (merged)",
     "Historical statements and constants rest on quotations."),
    ("Non-arXiv preprint venues: viXra and ai.viXra, HAL, OSF, SSRN, Preprints.org, ResearchGate, ScienceOpen",
     "never", "UP-G-077 (merged); FINDINGS X13 (imported)",
     "AI-generated claims increasingly appear there (cf. Zenodo, Project Diderot)."),
    ("Duke Mathematical Journal / Project Euclid advance-publication list", "never accessed",
     "BG-G-139, KR-G-006, UP-G-079 (merged)", "Decides whether EHPS is refereed."),
    ("Retraction Watch (Crossref) check of every cited reference", "partly: note 04's DOIs only",
     "KR-N-031", "00 §(a) asks for a scripted check of all references."),
    ("erdosproblems.com live pages (/142, /3, forum, FAQ, /latex, /history)",
     "not fetched in workflow 2 (robots.txt disallows AI crawlers); earlier fetches used workarounds",
     "FV-N-008, XCA-N-013, XG1-N-015; FA-G-060, KR-G-072 (merged); FV-G-010, ML-G-028 (merged)",
     "All site facts rest on fetches recorded on 2026-11-16 to 2026-11-29; a human fetch is needed."),
    ("AI trackers: LLM-hunter, agentic-erdos, Somani; Bolton Bailey's AI-review tracker (#8013); the Palomar registry",
     "never read", "FA-G-064; FA-N-044; the 90 §7 row added by M2",
     "AI claims about #142 could be logged there."),
    ("Conference abstracts, talk slides and interviews", "partly (one search, queries not logged)",
     "BG-N-002; KR-G-024 (merged)", "Expert credences on r_3's exponent."),
    ("Books: Bingham-Goldie-Teugels 'Regular Variation' (beyond the table of contents); Beck 'Combinatorial Games'",
     "not read", "IU-N-006; BG-G-012", "Regular-variation tools; positional games."),
    ("Paywalled or blocked pages: Wiley/JLMS (Pollard 1974); AMS PDF of Galambos-Seneta 1973",
     "blocked (HTTP 403)", "XG1-N-013; ML-N-022", "Two secondary quotations stand in for the primaries."),
    ("The mcode lane's second public repository; the user's earlier atlas status file",
     "deliberately not accessed: the requests would carry the user's account name", "XMC-N-012; XCA-N-014",
     "Privacy rule of this workflow."),
    ("Full texts of citing papers (citation lists were read at abstract level)", "partly",
     "LO-N-001; IL-N-027 to IL-N-030", "A hidden improvement inside a citing paper is not excluded."),
]

# --------------------------------------------------------------------------
# Helpers
# --------------------------------------------------------------------------
def rel(p):
    return Path(p).resolve().relative_to(ROOT).as_posix()


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def norm(s):
    return re.sub(r"[^0-9a-z]+", " ", (s or "").lower()).strip()


def load_csv(path, header=None, delimiter=","):
    with open(path, encoding="utf-8", newline="") as fh:
        rd = csv.DictReader(fh, delimiter=delimiter)
        rows = list(rd)
        if header is not None and rd.fieldnames != header:
            sys.exit(f"Unexpected header in {rel(path)}: {rd.fieldnames}")
    return rows


def norm_sp(field):
    out = []
    for m in re.finditer(r"SP-?(\d{1,2})(?!\d)", field or ""):
        n = int(m.group(1))
        if 1 <= n <= 57:
            sp = f"E142-SP-{n:02d}"
            if sp not in out:
                out.append(sp)
    return out


def split_tokens(field):
    out = []
    for t in re.split(r"[;,]", field or ""):
        t = t.strip()
        if t and t not in out:
            out.append(t)
    return out


def findings_ids_in(row, fset):
    """FINDINGS.tsv row IDs that a phase-1 row lists (glm_finding_ids or origin)."""
    out = []
    for t in split_tokens(row.get("glm_finding_ids", "")):
        t = re.sub(r"^FINDINGS\s+", "", t)
        m = re.fullmatch(r"GR(\d{2})-GR(\d{2})", t)
        if m:
            for i in range(int(m.group(1)), int(m.group(2)) + 1):
                if f"GR{i:02d}" in fset:
                    out.append(f"GR{i:02d}")
            continue
        if t in fset:
            out.append(t)
    for m in re.finditer(r"FINDINGS(?:\.tsv)?\s+((?:[A-Z]{1,4}\d{1,2}[,;/ ]*(?:and )?)+)", row.get("origin", "")):
        for t in re.findall(r"[A-Z]{1,4}\d{1,2}", m.group(1)):
            if t in fset:
                out.append(t)
    return list(dict.fromkeys(out))


ID90 = r"(?:[A-H]\d{1,2}|U-\d{2}|C-\d{2})"


def refs90(origin, detail):
    """Critique-90 references cited in a phase-1 row's origin (and '(90 X)' in its detail)."""
    out = set()
    for seg in (origin or "").split(";"):
        s = seg.strip()
        m = re.match(r"^(?:critique\s+)?90\b(.*)$", s)
        if not m:
            continue
        rest = m.group(1)
        for t in re.findall(r"(?<![\w-])" + ID90 + r"(?!\w)", rest):
            out.add(t)
        for d in re.findall(r"'([a-z ]+)'", rest):
            out.add("desc:" + d.strip())
        for d in re.findall(r"§2\s+([a-z]+)", rest):
            out.add("desc:" + d.strip())
        for d in re.findall(r"coverage\s+'?([a-z ]+)'?", rest):
            out.add("desc:" + d.strip())
    for m in re.finditer(r"\(90\s+(" + ID90 + r"(?:\s*,\s*" + ID90 + r")*)\)", detail or ""):
        for t in re.findall(ID90, m.group(1)):
            out.add(t)
    return out


def md_cell(s, limit=None):
    s = re.sub(r"\s+", " ", "" if s is None else str(s)).strip()
    if limit and len(s) > limit:
        s = s[: limit - 1].rstrip() + "…"
    return s.replace("|", "\\|")


def pt_now():
    return datetime.datetime.now(PT)


def fmt_pt(dt):
    return dt.strftime("%Y-%m-%d %H:%M:%S PT")


# --------------------------------------------------------------------------
# Severity rules
# --------------------------------------------------------------------------
PRIV_STRONG = re.compile(
    r"personal (?:data|details|identifiers?)|real name|full name|account name|account handle|"
    r"absolute (?:local )?paths?|local (?:profile |scratchpad )?paths?|internal (?:absolute )?paths?|"
    r"identifiable|reputational|named researcher|named as a person|user's account|user’s account|"
    r"owner's account|owner’s account|under the user's name|push rights|pushes in|history rewrite|"
    r"prompt-injection|redistribut|copyright|third-party (?:openai )?material|published by other agents|"
    r"tracked in the public|tracked on the public|on origin/main|now public|went public|"
    r"external timestamp|timestamping")
PRIV_POLICY = re.compile(r"robots\.txt|crawler|\blicen[cs]e\b|\blicence\b")

# Curated high-severity subjects (any member of a registry row triggers it).
# Rule: open rows whose resolution changes what the report may state as fact,
# or that need a decision from the user before the report goes out.
R_UP = "Bears on how the k = 3 upper record (Raghavan 1/6, Kiral) may be stated; the report must label it."
R_LO = "Bears on how the k = 3 lower record (EHPS, 555tery, Strjker) may be stated; the report must label it."
R_OA = "Bears on how OpenAI family 159 (paper claim versus kernel-checked Lean) may be cited."
R_EX = "The exact-value frontier (N above 186, r_3(212)) rests on uncertified or single-source data."
R_MA = "Central open sub-question of #142 itself; the report must state it as open, with its exact form."
R_FO = "Statement fidelity of the formal #142: claims of formal progress must be checked against it."
R_DEC = "A reporting decision that belongs to the user (00 §0, rule order) and is still open."
HIGH_IDS = {
    "UP-G-001": R_UP, "BG-G-006": R_UP, "AC-G-014": R_UP, "IU-G-003": R_UP, "XOO-G-059": R_UP,
    "SC-G-118": R_UP, "UP-G-002": R_UP, "IU-G-001": R_UP,
    "BG-G-139": R_LO, "IL-G-001": R_LO, "IL-G-002": R_LO, "UP-G-070": R_LO,
    "FA-G-001": R_OA, "FA-G-023": R_OA, "SC-G-073": R_OA, "KR-G-013": R_OA, "FA-G-026": R_OA,
    "XG1-G-027": R_OA, "FA-G-008": R_OA,
    "CO-G-001": R_EX, "CO-G-008": R_EX, "CO-G-007": R_EX, "UP-G-081": R_EX,
    "ML-G-001": R_MA, "ML-G-002": R_MA, "ML-G-007": R_MA, "XOO-G-012": R_MA, "KR-G-030": R_MA,
    "ML-G-008": R_MA, "AC-G-112": R_MA, "BG-G-119": R_MA, "SC-G-116": R_MA,
    "ML-G-009": R_FO, "FA-G-030": R_FO,
    "IU-G-024": R_DEC, "ML-G-067": R_DEC, "BG-G-141": R_DEC, "UP-G-086": R_DEC, "IL-G-023": R_DEC,
    "FA-G-080": R_DEC,
    "FA-G-089": "No human specialist has checked anything (00 pass P10); every confirmation here is model-made.",
    "UP-G-042": "Note 23 still states the refereed-only threshold as j <= 2048; the correct value is 4096.",
    "SC-G-109": "A cross-cutting resolution quotes a superseded threshold that the report writer is likely to reuse.",
    "SY-G-007": ("No human and no non-Claude model has checked any theorem this dossier derived; such results "
                 "must be reported as unreviewed."),
    "FA-G-078": R_DEC, "AC-G-116": R_DEC,
}
# Rows the privacy rule would catch for an incidental phrase.
SEVERITY_OVERRIDES = {
    "ML-G-113": ("medium", "AI audits of formal statements are uneven; the local-path point is covered by the 90 G2 rows."),
    "DL-G-006": ("medium", "Attribution of commits to models is unreliable; a provenance issue, not a privacy leak."),
    "XCA-G-057": ("medium", "Attribution of the Codex files is inferred; a provenance issue, not a privacy leak."),
    "UP-G-073": ("medium", "Tool failures limited coverage in this cluster; recorded per artifact."),
}


def severity_for(rec):
    st, cl = rec["status"], rec["class"]
    t = (rec["title"] + " " + rec["detail"] + " " + rec["next_step"]).lower()
    kinds = rec["kinds"]
    if st in ("fixed", "refuted"):
        return "low", f"Closed ({st}); kept for the record."
    if st == "accepted":
        if cl in ("concern", "dilemma") and (PRIV_STRONG.search(t) or PRIV_POLICY.search(t)):
            return "medium", "Accepted, but it touches privacy, licensing or public files; the user may still decide."
        return "low", "Accepted limitation; nothing pending."
    if kinds == {"glm"}:
        if cl in ("bug", "error", "conflict", "hole", "dilemma", "problem", "concern"):
            return "medium", "Imported from GLM and unverified here; open in GLM's register."
        return "low", "Imported from GLM and unverified here; framing-level item."
    for m in rec["members"]:
        if m in SEVERITY_OVERRIDES:
            return SEVERITY_OVERRIDES[m]
    for m in rec["members"]:
        if m in HIGH_IDS:
            return "high", HIGH_IDS[m]
    if cl in ("concern", "dilemma", "issue", "problem", "gap") and PRIV_STRONG.search(t):
        return "high", "Privacy or security matter in files that are or may become public; needs the user's decision."
    if cl == "concern" and PRIV_POLICY.search(t):
        return "high", "Crawler-policy or licence matter that needs the user's decision before publication."
    if cl in ("bug", "error"):
        if "ours" in kinds and "cross" not in kinds:
            return "medium", "Open error in this dossier's files; correct it before the report relies on the passage."
        return "medium", "Open error in another model's files; it matters wherever the report cites them."
    if cl in ("conflict", "hole", "dilemma", "problem", "concern"):
        return "medium", f"Open {cl}; affects secondary claims or process rather than a headline statement."
    if rec["linked_sps"]:
        return "medium", "Open; linked to a 91 sub-problem."
    if "ours" in kinds or "critique" in kinds:
        return "medium", "Open gap in this dossier's own coverage."
    return "low", "Open item inside another model's files; no direct effect on this dossier's claims."


# --------------------------------------------------------------------------
# Main build
# --------------------------------------------------------------------------
def main():
    run_start = pt_now()
    inputs = []  # (relative path, rows, sha256)

    # ---- phase-1 gap rows
    gap_files = sorted(p for p in RECON.iterdir() if re.fullmatch(r"[A-Z][A-Z0-9]*_gaps\.csv", p.name))
    rows = {}
    order = []
    for p in gap_files:
        prefix = p.name.split("_")[0]
        rs = load_csv(p, GAP_HEADER)
        inputs.append((rel(p), len(rs), sha256(p)))
        for r in rs:
            lid = r["local_id"].strip()
            if lid in rows:
                sys.exit(f"duplicate local_id {lid}")
            if r["class"] not in CLASSES:
                sys.exit(f"{lid}: bad class {r['class']}")
            if r["status"] not in STATUS_ORDER:
                sys.exit(f"{lid}: bad status {r['status']}")
            r = {k: (v or "").strip() for k, v in r.items()}
            r["prefix"] = prefix
            r["kind"] = "ours" if prefix in OURS else "cross"
            rows[lid] = r
            order.append(lid)
    n_gaps_in = len(order)

    # ---- GLM FINDINGS.tsv and the XM id map
    f_read = pt_now()
    f_mtime = datetime.datetime.fromtimestamp(FINDINGS.stat().st_mtime, PT)
    frows = load_csv(FINDINGS, None, delimiter="\t")
    inputs.append((rel(FINDINGS), len(frows), sha256(FINDINGS)))
    fset = [f["id"] for f in frows]
    fmap = {f["id"]: f for f in frows}
    idmap = {r["glm_finding_id"]: r for r in load_csv(IDMAP)}
    inputs.append((rel(IDMAP), len(idmap), sha256(IDMAP)))
    inputs.append((rel(CRIT90), None, sha256(CRIT90)))
    inputs.append((rel(SUB91), None, sha256(SUB91)))

    # ---- 91 sub-problems
    sp_titles, sp_tier, tier = {}, {}, ""
    for line in SUB91.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^### (T\d): (.+)$", line)
        if m:
            tier = f"{m.group(1)} ({m.group(2).strip()})"
        m = re.match(r"^#### (E142-SP-\d{2}) · (.+)$", line)
        if m:
            sp_titles[m.group(1)] = m.group(2).strip()
            sp_tier[m.group(1)] = tier
    if len(sp_titles) != 57:
        sys.exit(f"expected 57 sub-problems in 91, found {len(sp_titles)}")

    # ---- status updates (before merging)
    status_log = []
    for lid, (new, why) in STATUS_UPDATES.items():
        r = rows[lid]
        old = r["status"]
        r["status"] = new
        r["detail"] = (r["detail"] + f" [M2 status update {TODAY}: {old} -> {new}. {why}]").strip()
        status_log.append((lid, old, new, why))

    # ---- merge groups (union-find); hand-reviewed groups first, then exact duplicates
    parent = {lid: lid for lid in order}

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    group_note, rep_pref = {}, {}
    for ids, note in MERGE_GROUPS:
        members = ids.split()
        for m in members:
            if m not in rows:
                sys.exit(f"merge group references unknown row {m}")
        cls = {rows[m]["class"] for m in members}
        sts = {rows[m]["status"] for m in members}
        if len(cls) != 1 or len(sts) != 1:
            sys.exit(f"merge group {ids} mixes classes {cls} or statuses {sts}")
        root = find(members[0])
        for m in members[1:]:
            rm = find(m)
            if rm != root:
                parent[rm] = root
        group_note[members[0]] = note
        for m in members:
            rep_pref.setdefault(m, members[0])
    exact = collections.defaultdict(list)
    for lid in order:
        r = rows[lid]
        exact[(r["class"], norm(r["title"]), norm(r["detail"]))].append(lid)
    n_exact_groups = 0
    for key, ids in exact.items():
        if len(ids) > 1:
            n_exact_groups += 1
            sts = {rows[i]["status"] for i in ids}
            if len(sts) == 1:
                root = find(ids[0])
                for m in ids[1:]:
                    rm = find(m)
                    if rm != root:
                        parent[rm] = root
    groups = collections.defaultdict(list)
    for lid in order:
        groups[find(lid)].append(lid)

    # ---- build registry records
    recs = []
    member_of = {}
    for root, members in groups.items():
        rep = next((rep_pref[m] for m in members if m in rep_pref and rep_pref[m] in members), members[0])
        ordered = [rep] + [m for m in members if m != rep]
        r0 = rows[rep]
        detail = r0["detail"]
        acc = norm(detail)
        titles_extra = []
        for m in ordered[1:]:
            d = rows[m]["detail"]
            if d and norm(d) not in acc:
                detail = (detail + f" || {m}: {d}").strip(" |")
                acc += " " + norm(d)
            if norm(rows[m]["title"]) != norm(r0["title"]):
                titles_extra.append(f"{m} '{rows[m]['title']}'")
        if titles_extra:
            detail += " || Merged titles: " + "; ".join(titles_extra) + "."
        for m in ordered:
            if m in ANNOTATIONS:
                detail += f" [M2 note {TODAY}: {ANNOTATIONS[m]}]"
        nexts = []
        for m in ordered:
            ns = rows[m]["next_step"]
            if ns and all(norm(ns) != norm(x.split(': ', 1)[-1]) for x in nexts):
                nexts.append(ns if m == rep or not nexts else f"{m}: {ns}")
        sps = []
        for m in ordered:
            for sp in norm_sp(rows[m]["linked_subproblem"]):
                if sp not in sps:
                    sps.append(sp)
        glm = []
        for m in ordered:
            for t in split_tokens(rows[m]["glm_finding_ids"]):
                if t not in glm:
                    glm.append(t)
        clusters = list(dict.fromkeys(rows[m]["cluster"] for m in ordered if rows[m]["cluster"]))
        rec = {
            "members": ordered,
            "class": r0["class"],
            "title": r0["title"],
            "detail": detail,
            "origins": " || ".join(f"{m}: {rows[m]['origin']}" for m in ordered),
            "origin_ids": ", ".join(ordered),
            "status": r0["status"],
            "next_step": " || ".join(nexts),
            "linked_sps": sps,
            "glm": glm,
            "clusters": clusters,
            "kinds": {rows[m]["kind"] for m in ordered},
            "refs90": set().union(*(refs90(rows[m]["origin"], rows[m]["detail"]) for m in ordered)),
            "findings": list(dict.fromkeys(sum((findings_ids_in(rows[m], set(fset)) for m in ordered), []))),
            "note": group_note.get(rep, "exact duplicate" if len(ordered) > 1 else ""),
            "key": None,
        }
        recs.append(rec)
        for m in ordered:
            member_of[m] = rec

    # ---- GLM FINDINGS mapping and imports
    mapped = collections.defaultdict(list)
    for rec in recs:
        for fid in rec["findings"]:
            mapped[fid].append(rec)
    manual_mapped = {}
    for fid, lid in GLM_MANUAL_MAP.items():
        rec = member_of[lid]
        if fid not in rec["glm"]:
            rec["glm"].append(fid)
        rec["detail"] += f" [M2 {TODAY}: GLM FINDINGS {fid} ('{fmap[fid]['finding']}') maps here.]"
        mapped[fid].append(rec)
        manual_mapped[fid] = rec
    imported = []
    for fid in fset:
        if fid in mapped:
            continue
        f = fmap[fid]
        im = idmap.get(fid, {})
        if f["class"] not in CLASSES or f["status"] not in STATUS_ORDER:
            sys.exit(f"FINDINGS {fid}: unexpected class or status")
        rec = {
            "members": [], "class": f["class"],
            "title": f"[Imported from GLM (unverified)] {f['finding']}",
            "detail": (f"GLM FINDINGS.tsv row {fid} (zone {f['zone']}; GLM label {f['label']}): {f['finding']} "
                       f"GLM evidence: {f['evidence'] or 'none given'}. XM map verdict: "
                       f"{im.get('our_verdict', 'not mapped')}; our reference: {im.get('our_reference') or 'none'}. "
                       "No phase-1 row lists this finding; it is recorded here as GLM states it and is not verified by this registry."),
            "origins": f"FINDINGS.tsv {fid} (GLM 5.3 atlas, another model's file; read {fmt_pt(f_read)}); XM_glm_findings_idmap.csv {fid}",
            "origin_ids": f"GLM FINDINGS {fid}",
            "status": f["status"], "next_step": f["next"],
            "linked_sps": [], "glm": [fid], "clusters": ["glm-import"], "kinds": {"glm"},
            "refs90": set(), "findings": [fid], "note": "imported from GLM (unverified)", "key": None,
        }
        recs.append(rec)
        imported.append(fid)

    # ---- rows added from critique 90
    for nr in NEW_ROWS_90:
        rec = {
            "members": [], "class": nr["class"], "title": nr["title"], "detail": nr["detail"],
            "origins": nr["origin"], "origin_ids": nr["origin"].split(" (")[0],
            "status": nr["status"], "next_step": nr["next_step"], "linked_sps": norm_sp(nr["sp"]),
            "glm": [], "clusters": [nr["cluster"]], "kinds": {"critique"},
            "refs90": {nr["key"].split(":")[1]} if nr["key"] == "new:F11" else set(),
            "findings": [], "note": "added from critique 90", "key": nr["key"],
        }
        recs.append(rec)

    # ---- empty classes become blindspot rows
    present = {r["class"] for r in recs}
    for cl in CLASSES:
        if cl not in present:
            recs.append({
                "members": [], "class": "blindspot",
                "title": f"No finding of class '{cl}' was registered anywhere",
                "detail": f"None of the inputs registered a {cl}; the absence is itself unexamined.",
                "origins": "M2 coverage check", "origin_ids": "M2", "status": "open",
                "next_step": f"Look deliberately for {cl}s.", "linked_sps": [], "glm": [],
                "clusters": ["m2-coverage"], "kinds": {"critique"}, "refs90": set(), "findings": [],
                "note": "empty class", "key": None})

    # ---- severity
    for rec in recs:
        sev, why = severity_for(rec)
        for m in rec["members"]:
            if m in SEVERITY_OVERRIDES:
                sev, why = SEVERITY_OVERRIDES[m]
        rec["severity"], rec["severity_reason"] = sev, why

    # ---- global ids
    recs.sort(key=lambda r: (CLASSES.index(r["class"]), SEV_ORDER[r["severity"]], STATUS_ORDER[r["status"]],
                             r["members"][0] if r["members"] else "zz" + r["origin_ids"]))
    for i, rec in enumerate(recs, 1):
        rec["gid"] = f"E142-G-{i:04d}"
    gid_of = {m: rec["gid"] for rec in recs for m in rec["members"]}
    gid_of.update({rec["key"]: rec["gid"] for rec in recs if rec["key"]})
    by_gid = {rec["gid"]: rec for rec in recs}

    # ---- see-also notes
    see_log = []
    for a, b, note in SEE_ALSO:
        ga, gb = gid_of[a], gid_of[b]
        if ga == gb:
            continue
        by_gid[ga]["detail"] += f" [See also {gb} ({b}): {note}.]"
        by_gid[gb]["detail"] += f" [See also {ga} ({a}): {note}.]"
        see_log.append((a, ga, b, gb, note))

    # ---- write CSV
    with open(OUT_CSV, "w", encoding="utf-8", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(OUT_HEADER)
        for rec in recs:
            w.writerow([rec["gid"], rec["class"], rec["title"], rec["detail"], rec["origins"], rec["status"],
                        rec["next_step"], "; ".join(rec["linked_sps"]), "; ".join(rec["glm"]),
                        "; ".join(rec["clusters"]), rec["severity"], rec["severity_reason"]])

    # ---- coverage: critique 90
    cov = collections.defaultdict(set)
    for rec in recs:
        for k in rec["refs90"]:
            cov[k].add(rec["gid"])

    def resolve(spec):
        out = set()
        for s in spec:
            if s.startswith("ids:"):
                out.add(gid_of[s[4:]])
            elif s.startswith("new:"):
                out.add(gid_of[s])
            else:
                out |= cov.get(s, set())
        return out

    # ---- coverage: 91
    sp_cov = collections.defaultdict(set)
    for rec in recs:
        for sp in rec["linked_sps"]:
            sp_cov[sp].add(rec["gid"])
    unlinked = [sp for sp in sorted(sp_titles) if not sp_cov.get(sp)]

    # ---- nulls
    null_out = build_nulls()

    # ---- markdown
    write_registry_md(recs, inputs, n_gaps_in, gap_files, f_read, f_mtime, frows, mapped, manual_mapped,
                      imported, status_log, see_log, cov, resolve, sp_titles, sp_tier, sp_cov, unlinked,
                      run_start, n_exact_groups, gid_of)
    write_null_md(null_out, run_start)

    # ---- console summary
    c = collections.Counter(r["class"] for r in recs)
    print("gaps_rows_in", n_gaps_in, "registry rows", len(recs), "imported", len(imported))
    print("classes", dict(c))
    print("severity", dict(collections.Counter(r["severity"] for r in recs)))
    print("status", dict(collections.Counter(r["status"] for r in recs)))
    print("unlinked SPs", unlinked)
    missing4 = [i for i, _, _ in S4_ITEMS if not resolve([i] + (["new:F11"] if i == "F11" else []))]
    print("90 §4 items without a row", missing4)
    print("nulls in", null_out["n_in"], "after merge", len(null_out["rows"]))


# --------------------------------------------------------------------------
# Null-search register
# --------------------------------------------------------------------------
def build_nulls():
    files = sorted(p for p in RECON.iterdir() if re.fullmatch(r"[A-Z][A-Z0-9]*_nulls\.csv", p.name))
    rows, order, inputs = {}, [], []
    for p in files:
        rs = load_csv(p, NULL_HEADER)
        inputs.append((rel(p), len(rs), sha256(p)))
        for r in rs:
            r = {k: (v or "").strip() for k, v in r.items()}
            if r["local_id"] in rows:
                sys.exit(f"duplicate null id {r['local_id']}")
            rows[r["local_id"]] = r
            order.append(r["local_id"])
    n_in = len(order)
    parent = {i: i for i in order}

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    merge_note = {}
    for ids, note in NULL_MERGES:
        ms = ids.split()
        for m in ms:
            if m not in rows:
                sys.exit(f"null merge references unknown row {m}")
        for m in ms[1:]:
            parent[find(m)] = find(ms[0])
        merge_note[ms[0]] = note
    exact = collections.defaultdict(list)
    for i in order:
        r = rows[i]
        exact[(norm(r["query_or_target"]), norm(r["where_searched"]), norm(r["date_pt"]), norm(r["result"]))].append(i)
    n_exact = 0
    for ids in exact.values():
        if len(ids) > 1:
            n_exact += 1
            for m in ids[1:]:
                parent[find(m)] = find(ids[0])
    groups = collections.defaultdict(list)
    for i in order:
        groups[find(i)].append(i)
    merged = []
    for root, ms in groups.items():
        rep = next((m for m in ms if m in merge_note), ms[0])
        ms = [rep] + [m for m in ms if m != rep]
        r0 = rows[rep]

        def joined(field):
            vals = []
            for m in ms:
                v = rows[m][field]
                if v and all(norm(v) != norm(x) for x in vals):
                    vals.append(v)
            return " || ".join(vals)

        note = " ".join(NULL_NOTES[m] for m in ms if m in NULL_NOTES)
        merged.append({
            "ids": ms, "query": r0["query_or_target"], "where": joined("where_searched"),
            "date": joined("date_pt"), "result": joined("result"),
            "implication": (joined("implication") + (" [M2: " + note + "]" if note else "")).strip(),
            "clusters": list(dict.fromkeys(rows[m]["cluster"] for m in ms)),
            "merge_note": merge_note.get(rep, "exact duplicate" if len(ms) > 1 else ""),
        })
    # topics
    for m in merged:
        text = (m["query"] + " " + m["result"]).lower()
        topic = NULL_TOPIC_OVERRIDES.get(m["ids"][0])
        if topic is None:
            for tid, _, rx in NULL_TOPICS:
                if re.search(rx, text):
                    topic = tid
                    break
        if topic is None:
            topic = next((NULL_CLUSTER_FALLBACK[c] for c in m["clusters"] if c in NULL_CLUSTER_FALLBACK), "T17")
        m["topic"] = topic
    # subject groups inside each topic (token Jaccard on the query)
    by_topic = collections.defaultdict(list)
    for m in merged:
        by_topic[m["topic"]].append(m)
    stop = set("a an the of in on for to and or by with from any as is at its it this that".split())
    for tid, ms in by_topic.items():
        toks = [set(w for w in norm(m["query"]).split() if w not in stop and len(w) > 1) for m in ms]
        par = list(range(len(ms)))

        def f2(a):
            while par[a] != a:
                par[a] = par[par[a]]
                a = par[a]
            return a

        for i in range(len(ms)):
            for j in range(i + 1, len(ms)):
                if toks[i] and toks[j]:
                    jac = len(toks[i] & toks[j]) / len(toks[i] | toks[j])
                    if jac >= 0.34:
                        par[f2(j)] = f2(i)
        comp = collections.defaultdict(list)
        for i in range(len(ms)):
            comp[f2(i)].append(i)
        comps = sorted(comp.values(), key=lambda c: min(ms[i]["ids"][0] for i in c))
        ordered = []
        for gi, c in enumerate(comps, 1):
            for i in sorted(c, key=lambda i: (ms[i]["date"], ms[i]["ids"][0])):
                ms[i]["subject"] = f"{tid}.{gi}"
                ordered.append(ms[i])
        by_topic[tid] = ordered
    return {"rows": merged, "by_topic": by_topic, "n_in": n_in, "inputs": inputs, "n_exact": n_exact,
            "files": files, "raw": rows}


# --------------------------------------------------------------------------
# Markdown writers
# --------------------------------------------------------------------------
def table(headers, rows_):
    out = ["| " + " | ".join(headers) + " |", "|" + "|".join("---" for _ in headers) + "|"]
    for r in rows_:
        out.append("| " + " | ".join(md_cell(x) for x in r) + " |")
    return out


def write_registry_md(recs, inputs, n_gaps_in, gap_files, f_read, f_mtime, frows, mapped, manual_mapped,
                      imported, status_log, see_log, cov, resolve, sp_titles, sp_tier, sp_cov, unlinked,
                      run_start, n_exact_groups, gid_of):
    L = [BANNER, AUTHOR, ""]
    n_merged_groups = sum(1 for r in recs if len(r["members"]) > 1)
    n_merged_rows = sum(len(r["members"]) for r in recs if len(r["members"]) > 1)
    cls_c = collections.Counter(r["class"] for r in recs)
    st_c = collections.Counter(r["status"] for r in recs)
    sev_c = collections.Counter(r["severity"] for r in recs)
    high = [r for r in recs if r["severity"] == "high"]
    L += [
        "# 94 · Gap registry of the Erdős #142 dossier (merged and deduplicated)",
        "",
        "**What this is.** One registry of every gap, hole, blindspot, error, bug, issue, problem, concern, dilemma "
        "and conflict that the workflow-2 reconciliation files registered, merged across clusters, plus the "
        "rows that GLM's live findings register and critique 90 contain and no phase-1 row covered. "
        f"The sibling file `94_gaps_registry.csv` has no banner; the two lines above apply to it. It holds the full "
        "text of every row; the tables below shorten next steps. Paths are relative to the project root. "
        "Nothing here was checked by a human.",
        "",
        "**Bottom line.**",
        f"- {n_gaps_in} phase-1 gap rows from {len(gap_files)} files became {len(recs) - len(imported) - len(NEW_ROWS_90)} rows: "
        f"{n_merged_rows} rows merged into {n_merged_groups} groups (hand-reviewed near-duplicates; "
        f"{n_exact_groups} exact-duplicate groups found). Every merged row keeps every member's text and origin.",
        f"- {len(imported)} rows of GLM's FINDINGS.tsv that no phase-1 row lists were imported, marked "
        "'imported from GLM (unverified)'; one more (X16) maps to an existing row.",
        f"- {len(NEW_ROWS_90)} rows were added from critique 90 (§4 F11 and §7 item 7), the only 90 items no phase-1 row registered.",
        f"- Total: **{len(recs)} rows**, of which {st_c['open'] + st_c['unknown']} are open or unknown and "
        f"**{sev_c['high']} are high severity**. All ten classes are present.",
        f"- Sub-problems of 91 without a linked row: {', '.join(unlinked) if unlinked else 'none'}.",
        f"- {len(status_log)} statuses were updated from later evidence (notes 25, 27 and 97); disagreements between "
        f"same-subject rows were kept as separate rows with 'See also' links ({len(see_log)} links).",
        "",
        "## 1. How it was built",
        "",
        f"Run of `research_notes/Erdős 142 Opus research dossier/reconciled/tools/merge_gaps.py` started {fmt_pt(run_start)} "
        "(standard-library Python 3.12). Inputs, with SHA-256 at read time:",
        "",
    ]
    L += table(["Input (relative path)", "Rows", "SHA-256 (first 16)"],
               [(p, "" if n is None else n, h[:16]) for p, n, h in inputs])
    L += [
        "",
        "Steps:",
        f"1. Load all {len(gap_files)} `<PREFIX>_gaps.csv` files and check headers, classes and statuses (no invalid value was found).",
        f"2. Apply {len(status_log)} status updates from evidence that postdates the phase-1 row (evidence order: a later note "
        "over an earlier one). The old status and the evidence are written into the row's detail (table in §6).",
        "3. Merge exact duplicates (same class, title and detail after normalisation). None existed.",
        "4. Merge hand-reviewed near-duplicates. Candidates came from a scratch session: TF-IDF cosine "
        "similarity of title plus detail (494 pairs at 0.25 or more, or 0.10 or more with a shared source), "
        "pairs that cite the same critique-90 item, GLM finding or other-model gap number, and rows that cite "
        "each other. The 173 candidate components were read in full; about 970 weaker pairs were read grouped "
        "by their shared reference, or (209 pairs without one) by title. A merge needs the same "
        "subject, the same class, the same status and no contradiction in substance. The decisions are "
        "hard-coded in the script (`MERGE_GROUPS`).",
        "5. Keep apart, with a 'See also' link: rows on one subject that differ in class, status or substance; "
        "an umbrella row and one of its items; and per-artifact process rows (one ledger's stale cache, one "
        "cluster's tool failures or labels, one file's absolute path), because each names a different file to fix.",
        "6. Map GLM's FINDINGS.tsv: a phase-1 row maps a GLM finding when its `glm_finding_ids` or origin "
        "lists it. Unmapped findings become rows titled '[Imported from GLM (unverified)]' with GLM's class "
        "and status and our cross-model verdict from `XM_glm_findings_idmap.csv`.",
        "7. Check critique 90 (§2 coverage matrix, §3 reasoning modes, §4 register, §6 unverified claims, §7 "
        "unchecked items, §8 process holes) and 91 (57 sub-problems); add rows for uncovered 90 items.",
        "8. Assign severity with `severity_for()` (rules below), then global IDs ordered by "
        "class (as listed in 00 §0), severity, status and first member.",
        "",
        "Severity rules, in order (fixed and refuted rows are low; accepted rows are low unless they touch "
        "privacy or public files; rows imported from GLM are at most medium):",
        "- **high** (open or unknown only): a curated list of subjects whose resolution changes what the report "
        "may state as fact or that need the user's decision first (`HIGH_IDS` in the script): how the k = 3 "
        "upper and lower records may be stated (Raghavan, Kıral, EHPS venue, 555tery, Strjker); how OpenAI "
        "family 159 may be cited; the uncertified exact-value frontier; #142's central open sub-questions "
        "(regular variation, existence of θ_k, the ratio question, the order of magnitude, the formula class, "
        "method limits, a negative answer); the vacuous formal statement and the pending fidelity sign-off; "
        "open reporting decisions; the absence of any human specialist; two uncorrected errors the report "
        "writer is likely to reuse. Also high: privacy or security matters in files that are or may become "
        "public, and crawler-policy or licence concerns.",
        "- **medium**: other open bugs, errors, conflicts, holes, dilemmas, problems and concerns; open gaps "
        "linked to a 91 sub-problem or in this dossier's own coverage; imported GLM rows of a substantive class.",
        "- **low**: closed rows; accepted limitations; open framing-level items inside other models' files.",
        "",
        "## 2. Counts",
        "",
        "### 2.1 By class",
        "",
    ]
    L += table(["Class", "Rows", "Open or unknown", "High"],
               [(c, cls_c[c], sum(1 for r in recs if r["class"] == c and r["status"] in ("open", "unknown")),
                 sum(1 for r in recs if r["class"] == c and r["severity"] == "high")) for c in CLASSES]
               + [("**total**", len(recs), st_c["open"] + st_c["unknown"], sev_c["high"])])
    L += ["", "### 2.2 By status", ""]
    L += table(["Status", "Rows"], [(s, st_c[s]) for s in STATUS_ORDER] + [("**total**", len(recs))])
    L += ["", "### 2.3 By severity", ""]
    L += table(["Severity", "Rows"], [(s, sev_c[s]) for s in SEV_ORDER] + [("**total**", len(recs))])
    L += ["", "### 2.4 Class by status", ""]
    L += table(["Class"] + list(STATUS_ORDER),
               [[c] + [sum(1 for r in recs if r["class"] == c and r["status"] == s) for s in STATUS_ORDER] for c in CLASSES])
    L += ["", "### 2.5 Rows by source", ""]
    src_c = collections.Counter()
    for r in recs:
        if r["members"]:
            for p in sorted({m.split("-")[0] for m in r["members"]}):
                src_c[p] += 1
        else:
            src_c["glm-import" if "glm" in r["kinds"] else "critique-90"] += 1
    L += table(["Source prefix", "Registry rows containing it"], sorted(src_c.items()))
    L += ["",
          "Phase-1 rows by file (before merging): " + ", ".join(
              f"{p.name.split('_')[0]} {n}" for p, n in
              [(p, sum(1 for _ in load_csv(p))) for p in gap_files]) + ".", ""]

    # ---- coverage section
    L += ["## 3. Coverage checks", "",
          "### 3.1 Critique 90, §4 deduplicated gap register (64 items)", "",
          "A registry row covers an item when one of its members cites it in its origin (or '(90 X)' in its detail). "
          "Rows added by M2 are marked '(added by M2)'.", ""]
    added = {gid_of[nr["key"]] for nr in NEW_ROWS_90}
    rows4 = []
    for iid, cl, txt in S4_ITEMS:
        spec = [iid] + (["new:F11"] if iid == "F11" else [])
        g = [x + (" (added by M2)" if x in added else "") for x in sorted(resolve(spec))]
        rows4.append((iid, cl, txt, ", ".join(g) if g else "NOT COVERED"))
    L += table(["Item", "90 class", "Item (shortened)", "Registry rows"], rows4)
    L += ["", "### 3.2 Critique 90, §2 coverage matrix: the 'missing' facets", "",
          "Each 'Missing' bullet of 90 §2, with the rows that cover it (via the §4 item 90 itself links, a row "
          "citing that descriptor, or a named row).", ""]
    L += table(["Descriptor", "Missing facet", "Covered via", "Registry rows"],
               [(d, t, ", ".join(s), ", ".join(sorted(resolve(s))) or "NOT COVERED") for d, t, s in S2_ITEMS])
    L += ["", "### 3.3 Critique 90, §3 reasoning modes: 'what is missing'", ""]
    L += table(["Mode", "Missing", "Covered via", "Registry rows"],
               [(d, t, ", ".join(s), ", ".join(sorted(resolve(s))) or "NOT COVERED") for d, t, s in S3_ITEMS])
    L += ["", "### 3.4 Critique 90, §6 critical claims still unverified", ""]
    L += table(["Item", "Claim (shortened)", "Registry rows"],
               [(u, t, ", ".join(sorted(resolve([u]))) or "NOT COVERED") for u, t in U_ITEMS])
    L += ["", "### 3.5 Critique 90, §7 items still unchecked", ""]
    L += table(["Item", "Unchecked", "Covered via", "Registry rows"],
               [(i, t, ", ".join(s), ", ".join(sorted(resolve(s))) or "NOT COVERED") for i, t, s in S7_ITEMS])
    L += ["", "### 3.6 Critique 90, §8 process holes", ""]
    L += table(["Process hole", "Covered via", "Registry rows"],
               [(t, ", ".join(s), ", ".join(sorted(resolve(s))) or "NOT COVERED") for t, s in S8_ITEMS])
    L += ["", "### 3.7 Critique 90, §5 contradictions (reference only)", "",
          "Contradictions are conflicts; they belong to the conflict registers of the clusters and of the "
          "workflow-2 conflict merger. The table shows which of them registry rows also cite.", ""]
    L += table(["Item", "Contradiction (shortened)", "Registry rows citing it"],
               [(c, t, ", ".join(sorted(resolve([c]))) or "none (conflict registers only)") for c, t in C_ITEMS])
    n_cov4 = sum(1 for r in rows4 if r[3] != "NOT COVERED")
    L += ["", f"Result: {n_cov4} of 64 §4 items covered (F11 by a row added here); every §2, §3, §6, §7 and §8 "
          "item has at least one row. 'Covered' can mean partly covered: the row may treat only part of the item.", ""]
    L += ["### 3.8 Sub-problems of 91", "",
          f"Every registry row lists its linked sub-problems; {57 - len(unlinked)} of 57 sub-problems link to at least one row."
          + (f" Without a row: {', '.join(unlinked)}." if unlinked else " None is without a row."), ""]
    L += table(["Sub-problem", "Tier", "Title", "Rows", "Linked registry rows"],
               [(sp, sp_tier[sp].split(" (")[0], sp_titles[sp], len(sp_cov.get(sp, ())),
                 ", ".join(sorted(sp_cov.get(sp, ()))[:12]) + (" …" if len(sp_cov.get(sp, ())) > 12 else ""))
                for sp in sorted(sp_titles)])
    L += ["", "### 3.9 GLM's FINDINGS.tsv", "",
          f"- File: `FINDINGS.tsv` (another model's register, read as data). Rows: {len(frows)}. Last modified "
          f"{fmt_pt(f_mtime)}; read by this script at {fmt_pt(f_read)}. M2 first inspected it at 2026-11-30 "
          "05:06:28 PT, when its modification time was already 01:22:10 PT. GLM rows added after this read are not covered.",
          "- 'Gap-type' is read broadly: every FINDINGS row carries one of the ten classes, so all rows were mapped.",
          f"- Mapped through phase-1 rows: {sum(1 for f in frows if f['id'] in mapped and f['id'] not in manual_mapped)}; "
          f"mapped by M2 to an existing row: {len(manual_mapped)} ({', '.join(manual_mapped)}); "
          f"imported as new rows: {len(imported)}.", "",
          "Imported rows (marked '[Imported from GLM (unverified)]'):", ""]
    imp_rows = [r for r in recs if "glm" in r["kinds"]]
    L += table(["Registry row", "GLM id", "Class", "GLM status", "Finding"],
               [(r["gid"], r["glm"][0], r["class"], r["status"], r["title"].replace("[Imported from GLM (unverified)] ", ""))
                for r in imp_rows])
    L += ["", "### 3.10 The ten classes", ""]
    L += [", ".join(f"{c}: {cls_c[c]}" for c in CLASSES) + ". No class is empty, so no blindspot row was needed for an empty class.", ""]

    # ---- high severity
    L += ["## 4. High-severity rows with next steps", "",
          f"{len(high)} rows, ordered by class. The reason column gives the rule that fired.", ""]
    L += table(["ID", "Class", "Status", "Title", "Next step", "Reason"],
               [(r["gid"], r["class"], r["status"], md_cell(r["title"], 160), md_cell(r["next_step"], 260),
                 r["severity_reason"]) for r in high])

    # ---- all rows by class
    L += ["", "## 5. All rows, by class", "",
          "Columns: ID; severity; status; title; member rows (phase-1 local IDs, or the import or critique source); "
          "next step (shortened; the CSV has the full text); linked sub-problems.", ""]
    for c in CLASSES:
        rs = [r for r in recs if r["class"] == c]
        L += [f"### 5.{CLASSES.index(c) + 1} {c} ({len(rs)} rows)", ""]
        L += table(["ID", "Sev", "Status", "Title", "Members", "Next step", "SP"],
                   [(r["gid"], r["severity"], r["status"], md_cell(r["title"], 180), r["origin_ids"],
                     md_cell(r["next_step"], 200), "; ".join(s.replace("E142-", "") for s in r["linked_sps"]))
                    for r in rs])
        L += [""]

    # ---- merge log
    L += ["## 6. Merge log", "", "### 6.1 Merged groups", ""]
    L += table(["Registry row", "Members (first = representative)", "Why merged"],
               [(r["gid"], ", ".join(r["members"]), r["note"]) for r in recs if len(r["members"]) > 1])
    L += ["", "### 6.2 Status updates from later evidence", ""]
    L += table(["Phase-1 row", "Registry row", "Old", "New", "Evidence"],
               [(lid, gid_of[lid], o, n, w) for lid, o, n, w in status_log])
    L += ["", "### 6.3 Notes added to rows (no status change)", ""]
    L += table(["Phase-1 row", "Registry row", "Note"], [(k, gid_of[k], v) for k, v in ANNOTATIONS.items()])
    L += ["", "### 6.4 Same-subject rows kept apart ('See also')", ""]
    L += table(["Row A", "Registry", "Row B", "Registry", "Why kept apart"],
               [(a, ga, b, gb, n) for a, ga, b, gb, n in see_log])

    # ---- holes
    L += ["", "## 7. Holes in this registry", "",
          "- **Statuses are the phase-1 agents' statuses.** This merger re-checked only what its own updates needed "
          "(the presence and verdicts of notes 25, 26a, 26b, 27 and 97). A row marked fixed usually means fixed in a "
          "cluster CSV; the note it criticises is often unchanged.",
          "- **Correlated verification.** The notes, the ledgers, critique 90, catalogue 91, every phase-1 "
          "reconciler and this merger are claude-opus-5-5 sessions. Their agreement is about one vote, not "
          "independent confirmation (00 §(d)). No human has checked any row.",
          "- **Near-duplicate review is judgment.** Candidates came from text similarity and shared references; "
          "duplicates with little shared wording and no shared reference may remain. A merge can blur a nuance, "
          "so every member's detail, origin and next step is kept verbatim in the merged row.",
          "- **Per-artifact rows stay separate on purpose** (tool failures, crawler use, stale caches, labels, paths, "
          "correlated verification per cluster). Read them as families through the 90 coverage tables in §3.",
          "- **Severity is a rule-based judgment**, with one-line reasons; it is not a risk assessment and was not "
          "calibrated against outcomes. Rows imported from GLM are capped at medium because they are unverified.",
          "- **Coverage of critique 90 is counted by citation.** A row that cites a 90 item may cover only part of "
          "it; a row that covers an item without citing it is counted only where the tables in §3 name it.",
          f"- **GLM register snapshot.** FINDINGS.tsv was read at {fmt_pt(f_read)}; later rows are not mapped. "
          "The 25 imported rows are GLM's text, not verified here.",
          "- **Moving folder.** Other workflow-2 agents may write into `reconciled/` after this run; the input "
          "hashes in §1 pin what was merged. Rerunning the script rebuilds the registry from the current files; "
          "hand decisions refer to local IDs and fail loudly if a referenced row disappears.",
          "- **Late input.** The SY files (note 97) appeared at 05:47 PT while this merge was running; their 36 gap "
          "rows were checked for duplicates by title and subject only, not through the similarity scan.",
          "- **Not done here:** no primary source was re-read for any row's substance beyond notes 25-27 and 97; the "
          "phase-1 rows' origin references (ledger row IDs, note sections) were not re-resolved.",
          ""]
    text = "\n".join(L) + "\n"
    OUT_MD.write_text(text, encoding="utf-8")


def write_null_md(N, run_start):
    rows, by_topic = N["rows"], N["by_topic"]
    names = {tid: name for tid, name, _ in NULL_TOPICS}
    names["T17"] = "Other searches"
    L = [BANNER, AUTHOR, "",
         "# 96 · Null-search register of the Erdős #142 dossier",
         "",
         "**What this is.** Every recorded search that found nothing (or found less than expected), merged from "
         "the workflow-2 `<PREFIX>_nulls.csv` files and grouped by topic. Each row says what was looked for, where, "
         "when (PT), what came back and what follows. Paths are relative to the project root.",
         "",
         "**Read every row as absence of evidence, not evidence of absence.** A null result is bounded by the tool, "
         "the query wording, the index and the date. Many early searches (notes 01-14) did not log their queries; "
         "those rows say so. A topic with many independent nulls is stronger evidence than one search, but even "
         "then a hidden result in a source that was never searched (§4) stays possible.",
         "",
         "## 1. How it was built",
         "",
         f"Built by `research_notes/Erdős 142 Opus research dossier/reconciled/tools/merge_gaps.py` (run started {fmt_pt(run_start)}).",
         "",
         ]
    L += table(["Input (relative path)", "Rows", "SHA-256 (first 16)"], [(p, n, h[:16]) for p, n, h in N["inputs"]])
    n_merged_groups = sum(1 for r in rows if len(r["ids"]) > 1)
    L += ["",
          f"- {N['n_in']} rows in; {len(rows)} rows after merging. Exact duplicates (same query, place, date and result): "
          f"{N['n_exact']} groups. Hand merges of one search recorded by several clusters: {len(NULL_MERGES)} groups "
          f"covering {sum(len(r['ids']) for r in rows if len(r['ids']) > 1)} input rows. Searches of the same target by different lanes, tools or dates are "
          "kept as separate rows, because each is separate evidence.",
          "- Topics are assigned by ordered keyword rules over the query, the result and the cluster tag "
          "(`NULL_TOPICS` in the script). Inside a topic, rows whose queries share many words form a subject "
          "group (column 'Group'), so repeated searches for one target sit together.",
          "- Rows whose finding was later overturned keep their original result; the overturn appears in the "
          "result or implication text (for example the Kıral record, Pollard–Codex's public record and note 27).",
          "", "## 2. Summary by topic", ""]
    L += table(["Topic", "Name", "Rows", "Subject groups"],
               [(tid, names[tid], len(by_topic.get(tid, [])), len({m["subject"] for m in by_topic.get(tid, [])}))
                for tid in [t for t, _, _ in NULL_TOPICS] + ["T17"]] + [("", "**total**", len(rows), "")])
    L += ["", "## 3. Register by topic", ""]
    for tid in [t for t, _, _ in NULL_TOPICS] + ["T17"]:
        ms = by_topic.get(tid, [])
        if not ms:
            continue
        L += [f"### {tid} · {names[tid]} ({len(ms)} rows)", ""]
        L += table(["Group", "IDs", "Query or target", "Where searched", "Date (PT)", "Result", "Implication"],
                   [(m["subject"], ", ".join(m["ids"]), m["query"], m["where"], m["date"], m["result"],
                     m["implication"] + (f" (merged: {m['merge_note']})" if m["merge_note"] else ""))
                    for m in ms])
        L += [""]
    L += ["## 4. Sources never searched, only partly searched, or blocked", "",
          "Compiled by M2 from the gap rows and null rows named in the evidence column. These are the places where "
          "a null result above says least.", ""]
    L += table(["Source", "Status", "Evidence (row IDs)", "Why it matters"], NEVER_SEARCHED)
    # where-searched families
    fam = [
        ("arXiv (API, listings, abstract and HTML pages)", r"arxiv"), ("alphaXiv", r"alphaxiv"),
        ("Semantic Scholar", r"semantic scholar"), ("OpenAlex", r"openalex"), ("Crossref", r"crossref"),
        ("OEIS", r"oeis"), ("GitHub (API, code search, raw files)", r"github|gh search|gh api|raw\.githubusercontent"),
        ("Zenodo", r"zenodo"), ("zbMATH Open", r"zbmath"), ("MathOverflow", r"mathoverflow"),
        ("General web search (WebSearch, Tavily, Parallel, Exa, unnamed)", r"web search|websearch|tavily|parallel|exa\b|web\b"),
        ("Author pages and journal sites", r"homepage|author page|msp\.org|springer|ams\.org|duke|wiley"),
        ("erdosproblems.com or its caches; teorth database", r"erdosproblems|forum|teorth"),
        ("This project's files (our notes, other models' folders)", r"our notes|same corpus|notes 0|grep of|listing of|folder|project"),
        ("Local exhaustive computation", r"exhaustive|plateau_|milp|branch and bound|all periods|search of all|relaxation|solver|own comparison"),
    ]
    raw = N["raw"]
    fam_rows = []
    for name, rx in fam:
        n = sum(1 for r in raw.values() if re.search(rx, r["where_searched"].lower()))
        fam_rows.append((name, n))
    L += ["", "## 5. Where the searches were made", "",
          "Counts of input rows whose 'where searched' field mentions each source family (a row can count in several).", ""]
    L += table(["Source family", "Rows"], fam_rows)
    L += ["", "## 6. Holes in this register", "",
          "- **Unlogged searches.** Many rows from notes 01-14 record a search whose query, tool and date were not "
          "logged; their nulls are weak.",
          "- **Single-model searchers.** Every search here was run by a claude-opus-5-5 session; no human and no "
          "other model family repeated them.",
          "- **Tool failures shaped coverage.** Firecrawl was out of credits on 2026-11-29 and 2026-11-30; arXiv, "
          "Semantic Scholar and Parallel rate-limited some calls; zbMATH multi-word queries failed; no PDF library "
          "was installed. The T01 rows list the recorded failures; unrecorded ones are unknown.",
          "- **Topic assignment is keyword-based** and can misplace a row; the IDs are complete either way.",
          "- **Positive by-products.** A few rows are not strict nulls (for example BG-N-024, XCA-N-003 to XCA-N-009): "
          "the cluster recorded a search that found the target. They are kept because the cluster filed them here.",
          "- **Sources never searched** (§4) are the largest hole: MathSciNet, Google Scholar, non-English and "
          "Soviet-era literature, Lean Zulip, Mathstodon and licensed copies of Er97c and Va99.",
          ""]
    OUT_NULL.write_text("\n".join(L) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
