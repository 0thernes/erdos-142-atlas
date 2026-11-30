# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT.
"""Assert that register counts quoted in the report's prose match the registers. Read-only.

Preserved in the finalize pass (2026-11-30 PT) from the report writer's ephemeral session
scratchpad (original SHA-256 a3fa1c2f0fb30d843a72d00af7e3c5580f2f57855a5fef20d1135ec985efbda9).
Changes: default paths resolve from this file's location; every phrase whose number the finalize
pass changed is now built from the computed value instead of a literal, so the check passes only
if the prose shows the registers' current counts; new checks cover the passages the finalize pass
rewrote; a list of stale phrases must be absent. Checks whose values did not change keep their
original phrase and condition.

Revised by claude-opus-5-5 (finalize pass, finalize fixer), 2026-11-30 PT, for the final
verifier's findings: the FV-01, FV-05 and FV-07 passages are checked in their corrected
wording; the cluster shares now include note 97's own rows (SY) and the post-snapshot delta
(DL), and the rankings the report states are asserted over every claim file; the 'see also'
count is split into links from the merge and links added in the finalize pass; and the
replaced wordings are added to the stale phrases.

Usage: py -3.12 -I -B assert_numbers.py [<notes_folder> <report_md>]
"""
import csv
import glob
import json
import os
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

csv.field_size_limit(10**9)
sys.stdout.reconfigure(encoding="utf-8")

HERE = Path(__file__).resolve()
NOTES_DEFAULT = HERE.parents[3]
REPORT_DEFAULT = HERE.parents[5] / "reports" / "Erd\u0151s 142 Opus research dossier.md"
TAG = "Finalize pass 2026-11-30 PT"
FIN = "finalize-pass"
WORDS = {1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six", 7: "seven", 8: "eight", 9: "nine"}


def read_csv(p):
    with open(p, encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def fmt(n):
    return f"{n:,}"


def main():
    if len(sys.argv) > 2:
        notes, report = sys.argv[1], sys.argv[2]
    else:
        notes, report = str(NOTES_DEFAULT), str(REPORT_DEFAULT)
    rec = os.path.join(notes, "reconciled")
    text = open(report, encoding="utf-8").read()
    # strip generated tables so that prose is checked
    prose = re.sub(r"<!-- BEGIN GEN:[a-z_]+ -->.*?<!-- END GEN:[a-z_]+ -->", "", text, flags=re.S)

    claims = read_csv(os.path.join(notes, "93_claims_ledger.csv"))
    gaps = read_csv(os.path.join(notes, "94_gaps_registry.csv"))
    conf = read_csv(os.path.join(notes, "95_conflicts_register.csv"))
    ml = read_csv(os.path.join(notes, "92_merge_log.csv"))
    md = read_csv(os.path.join(rec, "merge_decisions.csv"))
    g_by = {r["global_id"]: r for r in gaps}
    x_by = {r["global_id"]: r for r in conf}

    raw = defaultdict(dict)
    for kind in ("claims", "gaps", "conflicts", "nulls"):
        for p in glob.glob(os.path.join(glob.escape(rec), f"*_{kind}.csv")):
            raw[kind][os.path.basename(p)] = read_csv(p)
    n_raw = {k: sum(len(v) for v in d.values()) for k, d in raw.items()}

    nulls96 = 0
    with open(os.path.join(notes, "96_null_search_register.md"), encoding="utf-8") as fh:
        sec = ""
        for line in fh:
            if line.startswith("## "):
                sec = line[:6]
            if sec.startswith("## 3.") and re.match(r"^\| T\d\d\.", line):
                nulls96 += 1

    cst = Counter(r["status"] for r in conf)
    gst = Counter(r["status"] for r in gaps)
    vst = Counter(r["verify_status"] for r in claims)
    mdc = Counter((r["kind"], r["decision"]) for r in md)
    basis = Counter((r["kind"], r["decision"], r["basis"]) for r in md)
    exact_key_merges = sum(v for (k, d, b), v in basis.items() if k == "claim" and d == "merge" and b == "exact-key")
    hi = sum(1 for r in gaps if r["severity"] == "high")
    openunk = sum(1 for r in gaps if r["status"] in ("open", "unknown"))
    glm_imp = sum(1 for r in gaps if "Imported from GLM" in r["title"])
    multi_conf = sum(1 for r in conf if len([o for o in r["origins"].split(";") if o.strip()]) > 1)
    m1s = len({o.strip() for r in conf for o in r["origins"].split(";") if o.strip().startswith("M1-S")})
    n90 = sum(1 for r in conf for o in r["origins"].split(";") if o.strip().startswith("90-"))
    nm1 = sum(1 for r in conf for o in r["origins"].split(";") if o.strip().startswith("M1-"))
    conf_in = n_raw["conflicts"] + n90 + nm1
    fin_c = [r for r in claims if r["clusters"] == FIN]
    fin_g = [r for r in gaps if r["clusters"] == FIN]
    merge_claims, merge_gaps = len(claims) - len(fin_c), len(gaps) - len(fin_g)
    b5 = next(r["global_id"] for r in fin_c if r["dedup_key"].startswith("DENSITY|k=5|beta_5(D=6)"))
    oeis = next(r["global_id"] for r in fin_c if r["dedup_key"].startswith("SOURCE|k=-|licence|OEIS"))
    g_paths = next(r["global_id"] for r in fin_g if "(QA-B-12)" in r["title"])
    g_ident = next(r["global_id"] for r in fin_g if r["title"].startswith("Inferred real identity"))
    n_reclass = sum(1 for r in gaps if f"[{TAG}: class " in r["detail"])
    n_status = sum(1 for r in gaps if re.search(r"\[" + re.escape(TAG) + r": status \w+ -> ", r["detail"]))
    adopted = [r for r in ml if r["decision"].strip().lower().startswith("adopted")]
    adopted_new = [r for r in adopted if r["verdict"] == "new-to-us"]
    unl = sum(1 for r in adopted if not r["global_claim_id"].strip())
    unl_new = sum(1 for r in adopted_new if not r["global_claim_id"].strip())
    # gap-registry merge bookkeeping
    n_gap_files = len(raw["gaps"])
    gpat = re.compile(r"(?:^|[;|]\s*)([A-Z0-9]{2,4}-G-\d{3,4}[a-z]?)\s*:")
    ggroups = [r for r in gaps if len(gpat.findall(r["origins"])) > 1]
    gmembers = sum(len(gpat.findall(r["origins"])) for r in ggroups)
    links = set()
    for r in gaps:
        t = " ".join(r.values())
        for m in re.finditer(r"See also[^.]*", t):
            for i in re.findall(r"E142-G-\d{4}", m.group(0)):
                links.add(tuple(sorted((r["global_id"], i))))
    subs = {s.strip() for r in gaps for s in re.split(r"[;, ]+", r["linked_subproblems"]) if s.strip()}
    from90 = sum(1 for r in gaps if r["origins"].startswith("90"))
    fin_ids = {r["global_id"] for r in fin_g}
    m2_links = sum(1 for a, b in links if a not in fin_ids and b not in fin_ids)
    # raw logs left unchanged by the finalize privacy pass (pinned by manifests)
    plog = json.loads((HERE.parents[1] / "privacy_scrub_w1_log.json").read_text(encoding="utf-8"))
    n_logs = len(plog["left_unchanged"])

    # lane error shares
    def share(prefs):
        rows = [r for r in ml if r["map_row"].split("-")[0] in prefs]
        v = Counter(r["verdict"] for r in rows)
        return round(100 * (v["error-in-model"] + v["disagree"]) / len(rows), 1)

    shares = {"codex": share(("XCA",)), "opus": share(("XOO",)), "glm": share(("XG1", "XG2")),
              "neon": share(("XNE",)), "mcode": share(("XMC",))}

    # cluster correction / unverified shares over raw claim files
    def cl_share(prefix, statuses):
        rows = raw["claims"].get(f"{prefix}_claims.csv", [])
        c = Counter(r["verify_status"] for r in rows)
        return round(100 * sum(c[s] for s in statuses) / len(rows), 1) if rows else None

    prefixes = sorted(n.split("_")[0] for n in raw["claims"])
    corr_all = {p: cl_share(p, ("corrected", "refuted")) for p in prefixes}
    unv_all = {p: cl_share(p, ("unverified", "not-checked")) for p in prefixes}
    corr = {p: corr_all[p] for p in ("BG", "LO", "KR", "FV", "PL", "SY", "DL")}
    unv = {p: unv_all[p] for p in ("AC", "SC", "IU", "SY", "DL")}
    rank_unv = [p for p, _ in sorted(unv_all.items(), key=lambda kv: (-kv[1], kv[0]))][:5]
    rank_corr = [p for p, _ in sorted(corr_all.items(), key=lambda kv: (-kv[1], kv[0]))][:3]
    zero_corr = sorted(p for p, v in corr_all.items() if v == 0.0)
    low_corr = min((v, p) for p, v in corr_all.items() if v > 0)[1]
    n_dl = len(raw["claims"]["DL_claims.csv"])

    # dedup key census over the 14 non-SY claim files (as in note 97)
    keys_files = defaultdict(set)
    nrows = 0
    for name, rows in raw["claims"].items():
        if name.startswith("SY_"):
            continue
        for r in rows:
            nrows += 1
            keys_files[r["dedup_key"]].add(name)
    shared_keys = sum(1 for k, f in keys_files.items() if len(f) > 1)
    all_raw = Counter(r["verify_status"] for rows in raw["claims"].values() for r in rows)
    nonsy = Counter(r["verify_status"] for name, rows in raw["claims"].items() if not name.startswith("SY_") for r in rows)
    pct = lambda c, n: f"{100 * c / n:.1f}%"

    checks = [
        # abstract and section 1 (numbers changed by the finalize pass are built from the registers)
        (f"{fmt(n_raw['claims'])} claim rows became {fmt(merge_claims)} global claims ({fmt(len(claims))} ledger rows "
         f"after the finalize pass; {vst['refuted']} refuted; {vst['unverified'] + vst['not-checked']} unverified or not "
         "checked)", True),
        (f"{fmt(conf_in)} conflict rows became {len(conf)} conflicts ({cst['open']} still open)", True),
        (f"{fmt(n_raw['gaps'])} gap rows became a {fmt(merge_gaps)}-row registry ({fmt(len(gaps))} rows after the "
         f"finalize pass; {fmt(gst['open'])} open and {gst['unknown']} of unknown status, {hi} high severity)", True),
        (f"{n_raw['nulls']} null searches became {nulls96}", True),
        (f"of the {fmt(len(claims))} claims in the ledger ({fmt(merge_claims)} merged and {len(fin_c)} added in the "
         f"finalize pass), {fmt(vst['confirmed'])} are confirmed, {vst['corrected']} corrected, {vst['refuted']} refuted, "
         f"{vst['unverified']} unverified and {vst['not-checked']} not checked", True),
        (f"claims-ledger row {b5}, added in the finalize pass from merge-log row XMC-C-046", True),
        # section 13
        (f"{len(conf)} merged conflicts, {cst['open']} still open", True),
        (f"**{conf_in} input rows became {len(conf)} global conflicts**, of which {multi_conf} were built from two or "
         f"more origins, after {mdc[('conflict', 'merge')]} merge and {mdc[('conflict', 'keep-apart')]} keep-apart "
         "decisions", True),
        (f"The {cst['open']} open conflicts, generated from the CSV", True),
        (f"so {cst['open']} conflicts remain open", all(x_by[i]["status"] == "resolved" for i in ("E142-X-419", "E142-X-460", "E142-X-470"))
         and g_by["E142-G-0862"]["status"] == "fixed" and g_by["E142-G-0674"]["status"] == "open"),
        ("the duplicate row E142-X-470, kept apart by the merge, said \"open\" until the finalize pass closed it as "
         "resolved by E142-X-286 | resolved |", x_by["E142-X-470"]["status"] == "resolved"),
        # section 14
        (f"{fmt(n_raw['claims'])} cluster claim rows became {fmt(merge_claims)} global claims after "
         f"{mdc[('claim', 'merge')]} claim-merge decisions ({exact_key_merges} on identical normalised keys, "
         f"{mdc[('claim', 'merge')] - exact_key_merges} on reviewed near-duplicates) and {mdc[('claim', 'keep-apart')]} "
         f"keep-apart decisions; {m1s} merged groups were split again", True),
        (f"The finalize pass of 30 November added {len(fin_c)} ledger rows for adopted facts that this report states "
         f"({b5} and {oeis})", True),
        (f"six mappers produced {fmt(len(ml))} map rows", True),
        (f"claims-ledger row {oeis}, added in the finalize pass; register E142-X-383", True),
        (f"{fmt(unl)} of the {fmt(len(adopted))} adopted map rows, and {unl_new} of the {len(adopted_new)} adopted "
         "\"new-to-us\" rows, still carry no global claim ID", True),
        (f"| \u03b2\u2085(6) = 11/17 | {b5} (XMC check A; merge-log XMC-C-046) |", True),
        (f"| OEIS data are CC BY-SA 4.0 | {oeis} (glm-a check; register E142-X-383) |", True),
        ("0% (Codex/Astra)", shares["codex"] == 0.0),
        ("3.2% (the other Claude lane)", shares["opus"] == 3.2),
        ("9.8% (GLM)", shares["glm"] == 9.8),
        ("11.9% (Neon)", shares["neon"] == 11.9),
        ("14.0% (MiniMax)", shares["mcode"] == 14.0),
        # section 15
        (f"## 15. Gaps, holes and blindspots: {fmt(len(gaps))} registered rows, {fmt(openunk)} open or unknown, "
         f"{hi} high severity", True),
        (f"{fmt(n_raw['gaps'])} phase-1 rows from {n_gap_files} register files were merged into "
         f"**{fmt(merge_gaps)} registry rows**, of which {gmembers} rows were folded into {len(ggroups)} hand-reviewed "
         "groups", True),
        (f"{glm_imp} rows of the GLM findings register", True),
        (f"{from90} rows were added for critique-90 items", True),
        (f"reclassified {n_reclass} rows, updated {n_status} statuses and added {len(fin_g)} rows ({fmt(len(gaps))} "
         "rows in all)", True),
        (f"{len(links)} \"see also\" links ({m2_links} from the merge and {len(links) - m2_links} added in the "
         "finalize pass)", True),
        (f"all {len(subs)} sub-problems", True),
        (f"### 15.1 The {hi} high-severity rows", True),
        ("reclassified E142-G-0001, E142-G-0005 and E142-G-0013 as errors and E142-G-0012 and E142-G-0015 as issues",
         [g_by[i]["class"] for i in ("E142-G-0001", "E142-G-0005", "E142-G-0013", "E142-G-0012", "E142-G-0015")]
         == ["error", "error", "error", "issue", "issue"]),
        ("were high until the finalize pass added dated corrections next to every j \u2264 2048 in note 23 and the "
         "window qualifier to every register statement of 52,406 (C19 itself is workflow task text and still says "
         "52,406), and closed both rows (E142-G-0024, E142-G-0023)",
         all(g_by[i]["status"] == "fixed" and g_by[i]["severity"] == "low" for i in ("E142-G-0024", "E142-G-0023"))),
        # section 11.4 and 17
        (f"{pct(nonsy['corrected'], nrows)} corrected and {pct(nonsy['refuted'], nrows)} refuted among the "
         f"{fmt(nrows)} claim rows", True),
        (f"({pct(all_raw['corrected'], n_raw['claims'])} and {pct(all_raw['refuted'], n_raw['claims'])} among all "
         f"{fmt(n_raw['claims'])})", True),
        (f"beliefs and blockbusting ({corr['BG']}%)", True),
        (f"the k = 3 lower bounds ({corr['LO']}%)", True),
        (f"ratio cluster ({corr['KR']}%)", True),
        (f"formal-variants note ({corr['FV']}%, after the finalize pass closed FV-C-036 as refuted)",
         next(r for r in raw["claims"]["FV_claims.csv"] if r["local_id"] == "FV-C-036")["verify_status"] == "refuted"),
        ("and, at 0%, the plateau note, note 97's own rows and the post-snapshot delta",
         zero_corr == ["DL", "PL", "SY"] and low_corr == "FV"),
        (f"the share of claims corrected or refuted was highest for beliefs and blockbusting ({corr['BG']}%), the "
         f"k = 3 lower bounds ({corr['LO']}%) and the k \u2265 4 and ratio cluster ({corr['KR']}%)",
         rank_corr == ["BG", "LO", "KR"]),
        (f"analogues ({unv['AC']}%)", True),
        (f"structure and critique ({unv['SC']}%)", True),
        (f"imported upper bounds ({unv['IU']}%)", True),
        (f"the share unverified or not checked was highest for the {WORDS[n_dl]}-row post-snapshot delta (all "
         f"{WORDS[n_dl]} rows), analogues ({unv['AC']}%), note 97's own rows ({unv['SY']}%), structure and critique "
         f"({unv['SC']}%) and the imported upper bounds ({unv['IU']}%)",
         rank_unv == ["DL", "AC", "SY", "SC", "IU"] and unv["DL"] == 100.0),
        (f"{fmt(len(keys_files))} distinct keys in {fmt(nrows)} claim rows", True),
        (f"only {shared_keys} recurred", True),
        (f"the {n90} rows of critique 90's contradiction table and the {nm1} conflict rows", True),
        (f"bring the conflict inputs to the {conf_in} of section 13", True),
        # sections 17.5, 18.1 and 20
        (f"the finalize privacy pass of the workflow-1 files (registry {g_paths}, {g_ident})", True),
        (f"the earlier versions remain in the repository history (registry row {g_paths})", True),
        (f"{WORDS[n_logs].capitalize()} cross-model-audit logs still hold the project-root path in Python tracebacks",
         n_logs == 3 and all(x["matches"] for x in plog["left_unchanged"])),
        (f"redacted by the finalize privacy pass on 30 November, registry {g_ident})", True),
        ("**Finalize pass (30 November 2026 PT).**", True),
    ]
    stale = ["65 still open", "1,762 registered rows", "1,250 open or unknown", "The 85 high-severity rows",
             "1,237 open and 13", "of 1,717 merged claims", "28 refuted; 360", "formal-variants note (2.3%)",
             "no ledger row)", "merge-log only; no ledger row", "is for the next registry pass",
             "left to the next ledger pass", "no registry row lists all of them yet", "still says \"open\""]
    # wordings replaced by finalize_verifier_fixes.py (FV-01 to FV-13)
    stale += ["the share unverified or not checked was highest for analogues", "and the plateau note (0%)",
              "corrected them in place and closed their rows", "equal to origin/main as last fetched",
              "Committed files carry absolute local paths", f"(registry row {g_paths} since the finalize pass;",
              "still had the hashes listed", "which now have these SHA-256 values", "has no published heuristic model",
              "The question has essentially no literature of its own", "resolved / source-dependent by version",
              "found outside the project and used read-only", "Close the note-25 rows", "still have no row here",
              "depending on whether one admits an unreplayed Lean proof", "per author pages; no DOI) |",
              "have committed the whole notes folder"]
    ok = True
    n_ok = 0
    for phrase, cond in checks:
        present = phrase in prose
        good = bool(cond) and present
        n_ok += good
        print(("OK " if good else "FAIL"), "| in-prose:", present, "| value-match:", bool(cond), "|", phrase[:150])
        ok = ok and good
    for phrase in stale:
        absent = phrase not in prose
        print(("OK " if absent else "FAIL"), "| stale phrase absent:", absent, "|", phrase)
        ok = ok and absent
    print("shares", shares, "corr", corr, "unv", unv, "keys", len(keys_files), nrows, shared_keys)
    print("ranks: unverified", rank_unv, "corrected", rank_corr, "zero-corrected", zero_corr, "lowest non-zero",
          low_corr, "| see-also links", len(links), "of which from the merge", m2_links, "| raw logs kept", n_logs)
    print(f"{n_ok} of {len(checks)} count checks passed; {sum(p not in prose for p in stale)} of {len(stale)} stale "
          "phrases absent")
    print("ALL OK" if ok else "SOME CHECKS FAILED")


if __name__ == "__main__":
    main()
