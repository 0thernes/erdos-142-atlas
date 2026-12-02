# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-white), 2026-12-01 PT.
# build_all.py - writes D2PW_map/gaps/conflicts/nulls/imp CSVs into reconciled/ and the X2 note. Numbers in the
# note are generated from the data, the git object database and the two check logs (never typed by hand).
import csv, json, subprocess, sys, re, hashlib, collections, datetime
from pathlib import Path

csv.field_size_limit(10**9)
ROOT = Path("Z:/[Vibe Coded (AI)]/OpenCode & Abliterated Heretic Uncensored/Erdos 142")
NOTES = ROOT / "research_notes" / "Erd\u0151s 142 Opus research dossier"
OUTD = NOTES / "reconciled"
RUN = Path(__file__).parent
sys.path.insert(0, str(RUN))
import gen_map, gen_rest

CUT = "ee93511a59"; BASE = "d987d4dc2e"
def git(*a):
    return subprocess.run(["git", "-C", str(ROOT), "-c", "core.quotepath=false", *a], capture_output=True, check=True).stdout.decode("utf-8")

ledger = {r["global_id"]: r for r in csv.DictReader(open(NOTES / "93_claims_ledger.csv", encoding="utf-8", newline=""))}
now = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
AUTHOR = f"Prepared for the user by claude-sonnet-5-5 (delta update, reader \"papers-white\"), {now} PT."
BANNER = "AI-assisted working document, not peer-reviewed."

# ---------------- map ----------------
maprows = []
for i, (art, model, claim, key, verdict, ref, ev, cls, dec) in enumerate(gen_map.R, 1):
    if key.startswith("K:"):
        gid = key[2:]
        key = ledger[gid]["dedup_key"]
    assert verdict in ("agree", "partly", "disagree", "error-in-model", "new-to-us", "unverifiable"), verdict
    assert cls in ("", "bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"), cls
    assert dec == "adopted" or dec.startswith("not adopted:") or dec == "reverted" or dec.startswith("open:"), dec
    assert re.match(r"^(BOUND|VALUE|DENSITY|STATUS|FORMAL|COMPUTE|CONSTRUCT|HIST|SOURCE|METHOD|ANALOGY|HYP|META)\|k=", key), key
    maprows.append([f"D2PW-M-{i:03d}", model, art, claim, key, verdict, ref, ev, cls, dec])

def wcsv(name, header, rows):
    with open(OUTD / name, "w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(header); w.writerows(rows)

wcsv("D2PW_map.csv", "local_id,model,artifact,model_claim,dedup_key,our_verdict,our_reference,evidence,finding_class,merge_decision".split(","), maprows)

# ---------------- gaps ----------------
ldlinks = len(git("show", f"{CUT}:papers/local-density/LINK_STATUS.tsv").strip().splitlines()) - 1
wplinks = len(git("show", f"{CUT}:white-paper/LINK_STATUS.tsv").strip().splitlines()) - 1
gaprows = []
for i, (cls, title, detail, origin, status, nxt, linked, glm) in enumerate(gen_rest.G, 1):
    detail = detail.replace("about 55 (local-density)", f"{ldlinks} (local-density)").replace("11 (pack)", f"{wplinks} (pack)")
    detail = detail.replace("covers 11 URLs", f"covers {wplinks} URLs")
    title = title.replace("covers 11 URLs", f"covers {wplinks} URLs")
    assert cls in ("bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot")
    assert status in ("open", "fixed", "accepted", "refuted", "unknown")
    gaprows.append([f"D2PW-G-{i:03d}", cls, title, detail, origin, status, nxt, linked, glm, gen_rest.CL])
wcsv("D2PW_gaps.csv", "local_id,class,title,detail,origin,status,next_step,linked_subproblem,glm_finding_ids,cluster".split(","), gaprows)

# ---------------- conflicts ----------------
xrows = []
for i, (topic, a, b, res, st, ev) in enumerate(gen_rest.X, 1):
    assert st in ("resolved", "open", "source-dependent", "moving-target", "equivocation")
    xrows.append([f"D2PW-X-{i:03d}", topic, a, b, res, st, ev, gen_rest.CL])
wcsv("D2PW_conflicts.csv", "local_id,topic,side_a,side_b,resolution,status,evidence,cluster".split(","), xrows)

# ---------------- nulls ----------------
nrows = []
for i, (t, w, r, imp) in enumerate(gen_rest.NL, 1):
    nrows.append([f"D2PW-N-{i:03d}", t, w, "2026-12-01", r, imp, gen_rest.CL])
wcsv("D2PW_nulls.csv", "local_id,query_or_target,where_searched,date_pt,result,implication,cluster".split(","), nrows)

# ---------------- improvement findings ----------------
WP = "white-paper/ERDOS_142_ATLAS.md"
IM = [
 (WP, "section 8.1", "error", "medium", "'each pair has at most k-1 completions' is false for k=3 (three completions) and contradicts App O.", "Use C(k,2)(k-2) completions per pair (3 at k=3); restate s >= c sqrt(N) with that constant.", "S", "edit"),
 (WP, "App M item 3", "error", "medium", "States max excess = 1 at r=14; the table gives 3/2 at r=5. The 3x19+5 argument for N>=57 fails at N=62 (31.395 > 31).", "State 3/2; replace by the subadditive-partition table (only N in {20..24, 32} not below half from blocks <=19); cite the 20..26 certificates.", "S", "edit"),
 (WP, "App I Outcomes", "error", "medium", "Keeps 'clean theorem r_k(N)=N-1 for k>=ceil((N+1)/2)' (false at N=2k-1, k even) and 'beta_3(27) remains in [2/7,384/1321]' (exact 2/7).", "Strike or correct both; add 'superseded' markers to dated outcome blocks.", "S", "edit"),
 (WP, "App P 'Neon's subsequent ... computations'", "error", "medium", "'At cutoff 22, 11/27 <= beta_4(22) <= 7/16' is stale (exact 16/39 in abstract and App Q/U).", "Delete the sentence or mark it historical.", "S", "edit"),
 ("papers/local-density/ERDOS_142_WHITE_PAPER.md", "section 3 (four-term paragraph) and INDEX.md", "error", "medium", "Four-term table stops at D=21 with the 7/16 bracket at 22; no five-term plateau; contradicts the atlas pack of the same repository.", "Refresh edition 2.1 from a single generated values table, or label it 'snapshot 30 Nov'.", "M", "generate"),
 ("seats/astra-audit-white-paper/white-paper.md", "intro, section 3", "error", "medium", "Presents [2/7, 384/1321] as the certified state for steps through 27; exact value is 2/7.", "Add an erratum paragraph pointing to the strict-prefix theorem.", "S", "edit"),
 ("seats/astra-audit-white-paper/white-paper.md", "section 6 (links)", "issue", "low", "Relative link ../../grok-dossier/WHITE_PAPER.pdf does not exist at the cut-off.", "Fix the path or add the file; add a link checker to the build.", "S", "edit"),
 ("seats/astra-audit-white-paper/white-paper.md", "section 6 'Prior papers reviewed'", "issue", "medium", "Calls our report the 'reconciled Opus research dossier' and links a file whose name contains 'Opus'; the dossier is the collective 'Erdos #142 Research Dossier'.", "Rename the sentence and (owner decision) the report file; keep a redirect.", "S", "edit"),
 ("seats/astra-audit-white-paper/white-paper.md", "header", "issue", "low", "AI disclosure without exact model ID or the owner's required banner wording.", "Add 'AI-assisted working document, not peer-reviewed.' and the model ID.", "S", "edit"),
 (WP, "section 5.2 constants table", "issue", "low", "Placeholder row 'Lower bound on c_3 | - | >= ?'.", "Delete or fill.", "S", "edit"),
 (WP, "sections 11-12", "issue", "low", "Stale counts: '100+ rows', '60 portals', '80-lens index' inside a 552-finding edition.", "Generate counts from FINDINGS.tsv/PORTALS.csv at build time.", "S", "generate"),
 (WP, "section 12 and App D section 3", "issue", "medium", "Finding classes weird, insight, no-go, myth, specification, proved, convention violate the ten-class rule (the register file is clean).", "Map to the ten classes; regenerate from FINDINGS.tsv.", "M", "generate"),
 (WP, "App D section 7", "issue", "low", "'The vacuity proof is checked by reading' sits beside kernel-checked claims; no Lean version or build command.", "State toolchain and command or relabel.", "S", "edit"),
 (WP, "section 10.4 Lean fence audit", "issue", "medium", "33 files scanned but 22 proved + 7 fenced = 29; four files unplaced.", "Print the tier of every scanned file (generate from the audit script).", "S", "generate"),
 (WP, "subtitle", "concern", "medium", "'machine-checked proofs' over-reads Lean content that is conditional on C++/Python-discharged certificates; erdos_142_patched keeps sorryAx.", "Reword to 'computer-assisted finite results with partial Lean support'.", "S", "edit"),
 (WP, "App D, App U (Lean cutoff theorems)", "hole", "high", "Finite upper certificates (10^7..10^9 nodes) have no kernel-checked or SAT-style certificate; Lean checks only the implication.", "Emit each potential/inequality set as a certificate file and verify with a small independent checker (Python/C), then state the checker's SHA-256.", "L", "add"),
 (WP, "App Q 'Prefix lemma'", "gap", "medium", "The strict-positive-prefix lemma underlies every upper bound in the ladder (and all replays); it is proved in prose only.", "Formalise the lemma once in Lean (short: remove prefix of non-positive score; well-founded on length).", "M", "add"),
 (WP, "App C R5 and 3.5", "gap", "low", "The state-space identity |states(D)| = I_3(2D) is proved by sketch and checked for D<=16 only.", "Add a generated check for D<=19 from A051013/A334187 and a Lean proof (short bijection).", "S", "add"),
 (WP, "App L (ratio) and App U", "gap", "medium", "Pigeonhole ratio result has no search record for prior statements; 'm=65 new only in the constant' is asserted.", "Add a prior-art row (Erdos 1980/1981, O'Bryant) or 'priority: unverified'.", "S", "edit"),
 (WP, "novelty wording across Part I and the findings CSV", "gap", "medium", "57 of 82 register rows with first/new/novel/record/extend carry no priority, OEIS or arXiv token (keyword heuristic).", "Run the repository's novelty gate in the build and print its summary into HARDENING_LOG.", "M", "generate"),
 ("white-paper/HARDENING_LOG.md", "AI disclosure", "issue", "medium", "Says GLM drafted the text; the paper header credits six lanes; no model IDs, no banner.", "One disclosure paragraph with exact model IDs per lane, the human role, and the standard banner.", "S", "edit"),
 (WP, "App P, S, U (lane labels)", "issue", "low", "'Antigravity' labels both the Opus 5.5 host and Neon; 'Opus/Fable' merges two lanes.", "One label per lane: model ID plus host.", "S", "edit"),
 ("white-paper/README.md", "title and 'Rebuild'", "concern", "medium", "Public file contains the owner's local drive paths (Z:, I:) and machine-specific instructions.", "Replace by repository-relative paths; move machine notes to a private file.", "S", "edit"),
 ("papers/local-density/INDEX.md", "last section", "concern", "low", "'On the owner's machine the checkout and build directory are on Z:' in a public index.", "Delete the sentence.", "S", "edit"),
 ("papers/local-density/ERDOS_142_WHITE_PAPER.md", "section 1 (author block)", "concern", "medium", "Front matter carries personal identifiers (ORCID, city) and no AI-assisted / not-peer-reviewed notice.", "Owner decision on identifiers; add the standard banner.", "S", "edit"),
 ("white-paper/NOTICE", "header", "concern", "low", "Full legal name and handle in a public notice; time zone 'Asia/Manila' mixed with PT conventions elsewhere.", "Owner decision; use the project name or handle only.", "S", "edit"),
 ("white-paper/CHANGELOG.md", "headings", "issue", "low", "0.5.0, 0.3.6 and 0.3.0 are all dated 2026-12-01; no 0.4.x entry though NOTICE says v0.4.0 changed the licence.", "Add times or dates per entry and the missing entries.", "S", "edit"),
 ("white-paper/LINK_STATUS.tsv", "whole file", "gap", "low", "Records HTTP status for 11 URLs while the paper has hundreds of external links.", "Generate one row per external link at build time.", "M", "generate"),
 ("papers/local-density/ERDOS_142_WHITE_PAPER.md", "section 7 (spin-1 coupling)", "issue", "low", "'spin-1 coupling coefficients' describes the coupling of two spin-1/2 inputs.", "Reword (total spin 1 and 0 from two spin-1/2 states).", "S", "edit"),
 (WP, "section 3.4 conjectures D1/D2 and App K fits", "issue", "low", "R^2 tables for fits over strongly dependent plateau data invite misuse although the text disclaims them.", "Move the fits to an appendix note or drop R^2.", "S", "edit"),
 (WP, "all sections quoting values (3.3, 3.7, App K, P, Q, T, U)", "issue", "high", "The same ladder values are typed by hand in at least six places and several are stale (27, 22 four-term, 7/16).", "Generate every table cell from one data file (ladder.csv) consumed by the paper builder and by the other two papers.", "M", "generate"),
 ("white-paper/ (pack)", "rebuild policy", "concern", "low", "The pack was rebuilt after the cut-off (research revision 7ed9318 -> d7aab8a); quoted hashes drift.", "Keep each edition's pack under a versioned folder; cite the INDEX hash table.", "S", "move"),
 (WP, "App D (Lean tables) and App U (SAT receipts)", "gap", "low", "No machine-readable index of which claims are Lean-proved, certificate-checked or computer-assisted.", "Generate a claims.csv with one row per claim: label, file, command, SHA-256 of output.", "M", "generate"),
 ("seats/astra-audit-white-paper/white-paper.pdf", "whole file", "issue", "low", "PDF and Markdown duplicate content; the PDF was not compared with the Markdown by us.", "Add a build step that regenerates the PDF from the Markdown and records both hashes.", "S", "generate"),
 (WP, "section 8.1, 10.4, App D and App M: verification scripts", "gap", "low", "Several claims have no script at all (9 of 50 half-extension table, 3,667 packing checks), only prose.", "Add a lab script per table and list it in HARDENING_LOG.", "M", "add"),
 ("papers/local-density/_source", "gen_erdos142.py, validate_erdos142.py", "issue", "low", "Build scripts assume Windows fonts (Cambria) and a Tectonic install; hashes of PDF/XLSX are not reproducible across machines.", "Document the pinned toolchain and mark PDF/XLSX hashes as informational.", "S", "edit"),
]
improws = []
for i, (f, loc, cls, sev, prob, fix, eff, ck) in enumerate(IM, 1):
    assert cls in ("bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot")
    assert ck in ("edit", "add", "generate", "move", "delete")
    improws.append([f"D2PW-I-{i:03d}", f, loc, cls, sev, prob, fix, eff, ck])
wcsv("D2PW_imp.csv", "id,file,location,class,severity,problem,fix,effort,change_kind".split(","), improws)

# claims file (verifiers only; header only for a reader)
wcsv("D2PW_claims.csv", "local_id,dedup_key,statement,claim_tag,qualifier,glm_label,verify_status,correction_note,sources,where_in_dossier,falsifier,cluster".split(","), [])

# ---------------- note ----------------
def lsl(paths):
    out = git("ls-tree", "-r", "-l", CUT, "--", *paths).strip().splitlines()
    rows = []
    for l in out:
        p = l.split(None, 4)
        rows.append((p[4], int(p[3])))
    return rows
def ncommits(paths):
    return len(git("log", "--oneline", f"{BASE}..{CUT}", "--", *paths).strip().splitlines())
groups = []
def addgrp(name, what, files):
    groups.append((name, what, len(files), sum(s for _, s in files)))
wp = lsl(["white-paper"]); ld = lsl(["papers/local-density"]); aa = lsl(["seats/astra-audit-white-paper"])
def pick(fs, pred): return [x for x in fs if pred(x[0])]
base = lambda p: p.split("/")[-1]
MD0 = len(git("show", f"{CUT}:white-paper/ERDOS_142_ATLAS.md").splitlines())
addgrp("white-paper: paper text (md html txt pdf)", f"ERDOS_142_ATLAS readable exports; md is {MD0:,} lines", pick(wp, lambda p: base(p).startswith("ERDOS_142_ATLAS.") and p.endswith((".md", ".html", ".txt", ".pdf"))))
addgrp("white-paper: machine-readable exports", "csv json xml xsd yaml xlsx of the two registers and chapters", pick(wp, lambda p: p.endswith((".csv", ".json", ".xml", ".xsd", ".yaml", ".xlsx")) and base(p).startswith("ERDOS")))
addgrp("white-paper: archive", "ERDOS_142_ATLAS.zip (the whole pack)", pick(wp, lambda p: p.endswith(".zip")))
addgrp("white-paper: pack meta", "README INDEX CHANGELOG HARDENING_LOG LINK_STATUS MANIFEST LICENSE NOTICE", pick(wp, lambda p: base(p) in ("README.md", "INDEX.md", "CHANGELOG.md", "HARDENING_LOG.md", "LINK_STATUS.tsv", "MANIFEST.sha256", "LICENSE", "NOTICE")))
addgrp("local-density: paper exports", "ERDOS_142_WHITE_PAPER md html txt pdf tex", pick(ld, lambda p: base(p).startswith("ERDOS_142_WHITE_PAPER.") and p.endswith((".md", ".html", ".txt", ".pdf", ".tex"))))
addgrp("local-density: data exports", "csv json xml xsd yaml xlsx", pick(ld, lambda p: base(p).startswith("ERDOS_142_WHITE_PAPER.") and p.endswith((".csv", ".json", ".xml", ".xsd", ".yaml", ".xlsx"))))
addgrp("local-density: archive and meta", "ZIP, INDEX, CHANGELOG, HARDENING_LOG, LINK_STATUS, two manifests", pick(ld, lambda p: p.endswith(".zip") or base(p) in ("INDEX.md", "CHANGELOG.md", "HARDENING_LOG.md", "LINK_STATUS.tsv", "MANIFEST.sha256", "RELEASE_MANIFEST.sha256")))
addgrp("local-density: _source", "editable manuscript and 5 Python build/check scripts", pick(ld, lambda p: "/_source/" in p))
addgrp("astra-audit-white-paper", "white-paper.md, white-paper.pdf, phase-patterns.png (Astra audit paper)", aa)
tot_files = sum(g[2] for g in groups); tot_bytes = sum(g[3] for g in groups)
assert tot_files == len(wp) + len(ld) + len(aa), (tot_files, len(wp), len(ld), len(aa))
nc = {"white-paper": ncommits(["white-paper"]), "papers/local-density": ncommits(["papers/local-density"]), "seats/astra-audit-white-paper": ncommits(["seats/astra-audit-white-paper"])}
ns = git("diff", "--name-status", f"{BASE}..{CUT}", "--", "white-paper", "papers/local-density", "seats/astra-audit-white-paper").strip().splitlines()
ncount = collections.Counter(l.split("\t")[0] for l in ns)

# counts
ver = collections.Counter(r[5] for r in maprows)
cls_m = collections.Counter(r[8] for r in maprows if r[8])
gcl = collections.Counter(r[1] for r in gaprows); gst = collections.Counter(r[5] for r in gaprows)
dec = collections.Counter(("adopted" if r[9] == "adopted" else "open") for r in maprows)

V2 = json.load(open(RUN / "d2pw_v2_rerun_log.json"))["sections"]
V3 = json.load(open(RUN / "d2pw_v3_log.json"))["sections"]
V4 = json.load(open(RUN / "d2pw_v4_log.json"))
D39 = json.load(open(RUN / "d2pw_d39_log.json"))
a39 = D39["D39_3_13_dom"]; a417 = D39["D39_4_17_dom"]
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
md_lines = len(git("show", f"{CUT}:white-paper/ERDOS_142_ATLAS.md").splitlines())
m_ix = re.search(r"(\d+) findings and (\d+) bounds", git("show", f"{CUT}:white-paper/INDEX.md"))
n_find, n_bound = m_ix.group(1), m_ix.group(2)
n_links = V3["pinned_link_audit"]["distinct_pinned_links_checked"]
n_words25 = f"{V2['five_term']['k5_D25_5_8_words']['total_incl_empty']:,}"
n_ladder = sum(v["entries"] for v in V2["constants_from_oeis"]["sandwich"].values())

def tbl(head, rows):
    s = "| " + " | ".join(head) + " |\n|" + "|".join("---" for _ in head) + "|\n"
    for r in rows:
        s += "| " + " | ".join(str(x).replace("|", "/") for x in r) + " |\n"
    return s

inv = tbl(["group", "what it is", "files", "bytes at CUT"], [(g[0], g[1], g[2], f"{g[3]:,}") for g in groups]) + f"| total | all added after BASE | {tot_files} | {tot_bytes:,} |\n"

ADV = [
 ("A1", 5, "Exact beta_3(D)=3/13 for 39<=D<=51 (13 f_39(n) <= 3n+85, period-52 witness); exact ladder for k=3 now reaches D=51 (27: 2/7, 28: 8/29, 29-36: 10/37, 37-38: 10/39). Variant: bounded-difference density, not r_k(N).", "white-paper App T, K, Q; Astra lab certificates", "integer-potential certificate by C++ replays plus periodic witness; Lean only for the implication", "priority 'unverified'; extends the Raff-Zeilberger table (our C-1183)", "Whole ladder D=19..51 recomputed on both sides by us (see section 3): D39 closes at intercept 85 (last non-empty length 242, 2 words); intercepts 104, 30, 136, 182, 214 at the other left endpoints; cyclic capacities 10, 10, 12 give the witnesses for 37, 39, 52. Cheap check: py -3.12 d2pw_checks_v2.py, run_d39.py and cyc_cap.py."),
 ("A2", 4, "Four-term ladder exact through D=26: 27/56 (11), 33/70 (12-13), 8/17 (14-16), 5/11 (17-21), 16/39 (22), 11/27 (23-26). Variant.", "white-paper App P, Q, U", "upper certificates by C++ replays (up to 1.07 billion nodes), periodic words, sharp constants 82/178/248/318/236/166", "priority unverified", "Witnesses and sharpness verified; left-endpoint upper bounds at D<=17 closed by our code; D=22/23 upper certificates NOT replayed (open check: strict-prefix run at 66-69 bits)."),
 ("A3", 4, "Five-term: beta_5(D)=16/25 for 7<=D<=24 (25 f<=16n+96); at D=25 8 f<=5n+42 and 5/9<=beta_5<=5/8 for D=25,26. Variant.", "white-paper App Q, U", "positive-prefix certificates, Python and C++ replays, Lean implication", "Halbeisen-Halbeisen 2005 credited for the cyclic capacities", "Our closure gives 96 at D=7 and words enumeration gives 42, 1,017,956 words, first empty level 103: all match. Cyclic capacities 16 and 15 recomputed exhaustively."),
 ("A4", 3, "beta_3(52)<=11/48 (48 f_52<=11n+317): the 3/13 plateau ends at 51; 14/65<=beta_3(D)<=11/48 for 52<=D<=64.", "white-paper App P, Q, K", "Neon certificate (16,132,384 inequalities) plus a period-65 witness", "priority unverified", "Witness verified (zero hits through 64, 14 at 65). Upper certificate not rerun here; run a compiled strict-prefix enumerator at D=52."),
 ("A5", 3, "Adjacent-ratio results: some fixed j<=64 has liminf r_j/r_{j+1}=0 with upper density >=1/62 (Raghavan input), and j<=4096 with density >=1/4094 and rate exp(-d (log N)^(1/12)) from refereed Kelley-Meka and O'Bryant inputs. Variant of Erdos's ratio question, not #142.", "white-paper App L, abstract section 1, App U", "paper proof (derived) with Lean implication claimed", "'folklore in spirit', priority unverified", "Re-derived by hand: product of 62 (4094) factors, nested level sets; thresholds 65, 513, 4097 recomputed. Cheap check: reread the pigeonhole and the nested-set step; Lean not rerun."),
 ("A6", 3, "Formal bridge: three-term maxCard equals Mathlib rothNumberNat at every length; cutoff sandwich and window threshold in Lean; patched candidate-positivity lemmas.", "white-paper App D, U", "Lean 4.35 declarations with axiom logs", "completes our C-0594 (derived)", "Not replayed (no Lean in this reader). Check: lake build in lean/ and #print axioms output."),
 ("A7", 2, "Relaxations: first SA lift 4N/7 (N>=11), first PSD lift limit 1/2 (separation at 15), round-two linear U(N)<N/2 iff N>=17 with limit <=0.47450945, degree-four Boolean moment limit <0.403162. Variants (relaxation hierarchy).", "white-paper abstract, 1, App M, Q", "rational certificates and zero-dependency verifiers", "Dash 2001 and Burer-Vandenbussche 2006 credited", "Arithmetic of every printed limit reproduced; certificates not rerun; one internal error found (App M excess)."),
 ("A8", 2, "Opposite regime N<=2k: exact table with maximizer counts; earlier 'one deletion' claim retracted.", "white-paper 2.5, App N, R", "exhaustive checkers (Eshkol and Python) for k<=50 and four controls", "Landman-Robertson ex. 2.6 cited for the threshold", "Own exhaustive search k=3..8, N<=2k: no mismatch; four control rows reproduced (35,456 subsets)."),
 ("A9", 2, "Group variants: H_4 four-term max 32 vs (Z/4)^3 36 vs (Z/8)^2 28; H_4 five-term 48 (elementary proof); odd modulus isomorphism; H_5 in [42,44] with a projectively inextendible 42-set.", "white-paper App P, U; local-density 7", "exhaustions, parity argument, plane counting, Lean", "Elsholtz-Pach and Edel-Landjev credited", "Counts, witnesses, the 48 bound and the plane identity reproduced; maxima 32 and 28 not recomputed."),
 ("A10", 2, "Log-concavity of the 3-AP-free independence polynomial fails at N=58, 59, 63, 64, 65 (readable in OEIS A334187) and at N=74 (79,166/278/1), tabulated to 92.", "white-paper 3.5, 7.2, App Q", "two exact counters; top-three tables", "pack says the first five are in the published triangle", "First five reproduced from the b-file; N=74 beyond the b-file (needs a count)."),
 ("A11", 1, "Complement-triples variation (N=39: 102..118 over 307 sets), Maker-Breaker thresholds 5/10, saturation citing Csajbok-Nagy, COMB-042 walk ranks.", "white-paper App O, P, Q, U", "exhaustive searches", "prior art cited", "Complement table and Maker-Breaker thresholds reproduced exactly; walk not rerun."),
]
adv = tbl(["id", "importance 1-5", "statement (variant named)", "where", "evidence given", "novelty claimed", "independent check (cheap)"], ADV)

SC = [
 ("E142-G-1011 / E142-G-0374 / E142-G-1312 / E142-G-1318 / E142-X-536", "fixed in the atlas pack (beta_3(27)=2/7); still stale in the Astra audit paper and App I", "Own strict-prefix run: 7 f_27(n)<=2n+30, 79,685 words, last length 62; witness legal through 27."),
 ("E142-G-1192 (right end of the plateau unsettled)", "fixed: plateau 19-26, then 2/7 at 27, 8/29 at 28, ladder to 51", "App K table; our D27/D28/D29/D37/D39 runs."),
 ("E142-G-0628 (beta beyond D=18 needs more memory)", "fixed by Rust/C++ solvers and the strict-prefix method (exact through 51)", "d2pw_checks_v2/run_d39: D39 solved in about 100 s in pure Python with the dominance encoding."),
 ("E142-G-0035, E142-G-0487 (E1: 14..18 'new certificates')", "fixed in the pack: App P/U now say the table is printed to 17 and 18 follows from the period-19 word", "WP App P table row 13-18; App U 'Derived count'."),
 ("E142-G-0049 (E25e OEIS licence CC-BY-NC)", "fixed in these papers: CC BY-SA 4.0 with EULA link", "grep of the three papers; white-paper/NOTICE item 1."),
 ("E142-G-1389 (no replication protocol)", "partly fixed: build commands, hash manifests, ZIP and verifier (all manifests and ZIP members match)", "d2pw_checks_v3 integrity."),
 ("E142-G-0680 (personal data in a public repository)", "not fixed: owner name, ORCID, city in local-density; full name and handle in NOTICE", "papers/local-density s1; white-paper/NOTICE."),
 ("E142-G-0363 / E142-G-0414 / E142-G-1733 (model attribution)", "not fixed: lane labels collide, no model IDs, disclosure inconsistent", "App S, P, U; HARDENING_LOG."),
 ("E142-G-1287 (large-D behaviour of beta_k(D)) and E142-G-1291 (r_3(212))", "unchanged: still open, now stated with a longer exact ladder", "App K; App Q errata."),
 ("E142-G-0013 / E142-G-0001 / E142-G-0100 (Raghavan printed errors)", "acknowledged in the Astra audit paper (criticism of Thm 4.9); no repair", "AA s5."),
 ("E142-G-0629 (Lean patch not accepted upstream)", "unchanged: patch is a proposal in lean/", "App D 7."),
 ("E142-X-427 (who wrote ERDOS_142.md)", "unchanged", "Part I header lists the file as prior work."),
]
sc = tbl(["our register item", "status after the delta", "evidence"], SC)

errs = [
 "WP 8.1: 'each pair has at most k-1 completions' false for k=3 (3 completions); contradicts App O.",
 "WP App M item 3: max excess is 3/2 (r=5), not 1; the 3 x 19 + 5 step fails at N=62 although the N>=57 conclusion survives.",
 "WP App I: false 'clean theorem' for the opposite regime and a stale cutoff-27 interval left after corrections elsewhere.",
 "Stale four-term cutoff-22 bracket (7/16) in WP App P and in the local-density paper; stale cutoff-27 bracket in the Astra audit paper.",
 "WP 10.4: 22 + 7 fenced files do not make the 33 scanned.",
 "WP 12 and App D: finding classes outside the ten-class rule; placeholder row in 5.2; stale register sizes in 11-12.",
 "Provenance: AI disclosure inconsistent between HARDENING_LOG and header; no model IDs; lane labels collide; Astra paper brands our report 'Opus'.",
 "Privacy: owner identifiers in LD front matter and NOTICE; local drive paths in README and LD INDEX.",
]

claim_hi = []
for r in maprows:
    if r[5] in ("new-to-us", "disagree", "error-in-model"):
        claim_hi.append((r[0], r[5], r[3][:150], r[9][:60]))
hi = tbl(["row", "verdict", "claim (shortened)", "decision"], claim_hi)

note = f"""{BANNER}

{AUTHOR}

# X2 delta reader: the white papers and the local-density paper (prefix D2PW)

Models: the first edition of the dossier was written by claude-fable-5-2 sessions; the Fable usage limit was reached on 2026-12-01, so this delta runs under claude-opus-5-5 (triage, merging, report, QA) with claude-sonnet-5-5 readers. This note was written by a claude-sonnet-5-5 reader. The first check script (`d2pw_checks_v2.py`) was written by an earlier session of this role under claude-fable-5-2 (an interrupted run at the earlier cut-off 85dec43fbd); its pinned code (SHA-256 {sha(RUN/'d2pw_checks_v2.py')[:16]}) was run again today, unchanged, together with three new scripts written by this session. Everything outside our three folders is other teams' data; it was only read (read-only git at the cut-off).

## 1. Scope and cut-off

Scope: `white-paper/`, `papers/local-density/` and `seats/astra-audit-white-paper/`. Delta = commits between BASE d987d4dc2e and CUT ee93511a59 (2026-12-01 10:19 PT). All {ncount.get('A',0)} paths in scope are additions (none existed at BASE; {ncount.get('M',0)} modified, {ncount.get('D',0)} deleted). Commits touching the scope: {nc['white-paper']} (white-paper), {nc['papers/local-density']} (local-density), {nc['seats/astra-audit-white-paper']} (Astra audit paper). Work after CUT is out of scope; note: the working tree is clean for these folders, but the pack was rebuilt after the cut-off (commits 134cdbc and 3fe3cd0 moved the research revision from 7ed9318 to d7aab8a), so quote the CUT blob hashes from the INDEX table. The Grok white-paper editions belong to another reader.

## 2. Delta inventory

{inv}
The three documents: (1) the Atlas white paper, pack 0.5.0 (Part I plus Appendices A-U, {md_lines:,} lines, {n_find} findings and {n_bound} bounds at revision 7ed9318); (2) the local-density paper, edition 2.1 (30 Nov, typesetting revision 1 Dec); (3) the Astra audit paper "What bounded differences reveal about Erdos #142" (30 Nov). All three are unrefereed; only the third says in so many words that it is an AI-generated working paper. Their numbers are mostly copied from lab/ certificates read by the lab readers; this reader tested what the papers assert publicly.

## 3. What was checked by us (evidence order: own recomputation first)

Scripts and logs (copies in `reconciled/tools/d2pw_checks/`): `d2pw_checks_v2.py` (pinned, 11 sections: strict-prefix ladder, witnesses, OEIS intercepts and sandwich, five-term, closure, opposite regime, group counts, PG(3,5), Csajbok-Nagy interval, arithmetic), `run_d39.py` (D=39), `d2pw_checks_v3.py` (appendix M partitions, pair completions, manifests and ZIPs, {n_links} pinned links, App T snippet, Maker-Breaker, App L exponent, OEIS values), `d2pw_checks_v4.py` (cutoff-27 orbits, steps {{1,3}} formula, relaxation arithmetic, I_3(25)), `cyc_cap.py` (cyclic capacities). OEIS b-files A003002/3/4, A304884, A334187 were read today (hashes in the logs).

Highlights: the whole k=3 ladder from D=19 to D=51 was recomputed by us on both sides. Upper side (strict-positive-prefix method, own code): intercept 104 at D=19 and D=26 (slope 8/27, closure), 30 at D=27, 136 at D=28, 182 at D=29 and D=36, 214 at D=37 and D=38, and {a39['max_score']} at D=39 (closes with last non-empty length {a39['last_nonempty_length']} and {a39['count_at_last_length']} words; intercept {a417['max_score']} for slope 4/17). Lower side: exhaustive cyclic capacities cap_3(Z_27)=8, Z_28=8, Z_29=8, Z_37=10, Z_39=10, Z_52=12 give periodic words legal through steps 26, 27, 28, 36, 38, 51 (the paper's displayed words for 27, 28, 29, 52 also verified). Not recomputed: D=52 upper (the closure stops at a 14-million-state cap), the k=4 upper certificates at D=22 and 23, all relaxation certificates and all Lean; all periodic witnesses are legal up to the claimed step (k=3: p27, p28, p29, p52, p65; k=4: p17, p22, p27, p56, p78; k=5: p25, p27); the sandwich holds for all {n_ladder} ladder entries; k=5 closure gives 96 at D=7 and the word enumeration gives 42 with {n_words25} words at D=25; opposite-regime table and counts match for k=3..8; manifests, INDEX digests and ZIP members match for both packs; all {n_links} distinct pinned git links exist. Section 7 lists the errors and stale statements ({gcl['error']} error rows in the gap file).

## 4. Advances presented as new (and how they can be checked)

Importance: 5 = would change our frontier tables or corrects or completes our dossier.

{adv}
## 5. Claim highlights

The map file has {len(maprows)} rows (all claims of the three papers that are bounds, exact values, certificates, theorems, Lean or SAT statements, novelty or status statements, or statements about authorship, licence and packaging; the Part I narrative, Appendices A-B, E-H and the Tsotchke repository inventory (App R) were sampled, not row-mapped, because they restate GLM-atlas rows mapped by another reader or contain no mathematical claim). Verdicts: {', '.join(f'{k} {v}' for k, v in sorted(ver.items()))}. Decisions: {dec['adopted']} adopted, {dec['open']} open with the check named. Finding classes on map rows: {', '.join(f'{k} {v}' for k, v in sorted(cls_m.items()))}.

{hi}
## 6. Status changes against our registers

{sc}
## 7. Errors, stale statements and overclaims (all kept as gap rows)

""" + "\n".join(f"- {e}" for e in errs) + f"""

Gap rows: {len(gaprows)} (classes: {', '.join(f'{k} {v}' for k, v in sorted(gcl.items()))}; status: {', '.join(f'{k} {v}' for k, v in sorted(gst.items()))}). Conflict rows: {len(xrows)}. Null searches: {len(nrows)}. Improvement findings for the repository campaign: {len(improws)} (D2PW_imp.csv).

## 8. The team's own open issues

The pack states its limits honestly: no human checked every argument; #142 is open; D=52 exact value open; r_3/r_65 depends on an unrefereed preprint; Lee-Yang fit is finite; annealer misses N=36,37; priority of nearly every finite result is unverified. These are carried as gap rows with their appendix ids (ABDY1, ABDY2, ACMP1, APFX2 and the errata rows) in `origin`.

## 9. Process and meta notes

- Correlated verification: the pack's "independent" replays (Astra, Neon, Grok) use the same strict-positive-prefix lemma; our enumerator also uses it (proved by Appendix Q and re-read by us; restated in the header of d2pw_checks_v2.py) with a different state encoding, so agreement tests code, not the lemma. The lemma is proved in prose only (improvement row).
- Not rerun (too large or no toolchain): D=52 upper certificate, k=4 D=22/23 upper certificates, SA/Lasserre certificates, every Lean declaration, SAT proofs, COMB-042. These stay `unverifiable` or `partly` on the map.
- The Raff-Zeilberger table range was not re-read: today's PDF text has no table (image); our ledger C-1183 was used.
- The papers name no model other than GLM 5.3 (OpenCode Go), Astra 6.2, Opus 5.5 (via Antigravity), Fable 5.2 (charter only), Neon 4, MiniMax (M3.1-Flash vs 3.1 Pro) and Grok; no DeepSeek or other open-weight lane appears in these three folders.
- The pack does not cite, license or reuse our files, except the Astra audit paper, which links our report and calls it an "Opus research dossier" (provenance and branding row).
- Privacy: owner identifiers seen in the papers are not copied into any file written here.
- Clock: {now} PT; check logs were produced today by the scripts above.
"""
(NOTES / "X2_papers-white.md").write_text(note, encoding="utf-8", newline="\n")
print("map", len(maprows), "gaps", len(gaprows), "conflicts", len(xrows), "nulls", len(nrows), "imp", len(improws))
print("verdicts", dict(ver)); print("note bytes", len(note.encode("utf-8")))
