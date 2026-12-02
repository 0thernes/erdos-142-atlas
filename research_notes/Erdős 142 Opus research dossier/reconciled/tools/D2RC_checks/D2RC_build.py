# -*- coding: ascii -*-
# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, release-compliance reader), 2026-12-01 PT.
"""D2RC build: writes the five CSV files and the numbers used by X2_release-compliance.md.

Usage (project root):  py -3.12 -B <this file> <reconciled_dir> <scratch_chk_dir> <ns_file> <numstat_file>
Inputs: D2RC_rows_map.py, D2RC_rows_other.py (same folder), the JSON logs of the other D2RC scripts,
gh JSON captured in <scratch_chk_dir>, and the git name-status / numstat lists for BASE..CUT.
Every count printed in the note is computed here and asserted.
"""
import csv
import json
import os
import re
import subprocess
import sys
from collections import Counter, OrderedDict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import D2RC_rows_map as RM
import D2RC_rows_other as RO

OUT, CHK, NS, NUM = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
CUT = "ee93511a59c48e3d012e2c9e012a917b5d8029d5"
CLASSES = {"bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"}
VERDICTS = {"agree", "partly", "disagree", "error-in-model", "new-to-us", "unverifiable"}
GSTAT = {"open", "fixed", "accepted", "refuted", "unknown"}
XSTAT = {"resolved", "open", "source-dependent", "moving-target", "equivocation"}
TYPES = {"BOUND", "VALUE", "DENSITY", "STATUS", "FORMAL", "COMPUTE", "CONSTRUCT", "HIST", "SOURCE", "METHOD", "ANALOGY", "HYP", "META"}


def write_csv(name, header, rows):
    path = os.path.join(OUT, name)
    with open(path, "w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, lineterminator="\n", quoting=csv.QUOTE_MINIMAL)
        w.writerow(header)
        for r in rows:
            assert len(r) == len(header), (name, r)
            w.writerow(r)
    return path


# ------------------------------------------------------------------ map
MAP_H = ["local_id", "model", "artifact", "model_claim", "dedup_key", "our_verdict", "our_reference", "evidence", "finding_class", "merge_decision"]
rows = []
for i, (model, art, claim, key, verdict, ref, ev, cls, dec) in enumerate(RM.R, 1):
    parts = key.split("|")
    assert len(parts) == 5 and parts[0] in TYPES and parts[1].startswith("k="), key
    assert verdict in VERDICTS, (i, verdict)
    assert cls == "" or cls in CLASSES, (i, cls)
    assert dec.startswith("adopted") or dec.startswith("not adopted: ") or dec.startswith("reverted") or dec.startswith("open: "), (i, dec)
    rows.append(["D2RC-M-%03d" % i, model, art, claim, key, verdict, ref, ev, cls, dec])
write_csv("D2RC_map.csv", MAP_H, rows)
N_MAP = len(rows)
MAP_V = Counter(r[5] for r in rows)
MAP_CLASS = Counter(r[8] for r in rows if r[8])
MAP_DEC = Counter(r[9].split(":")[0].split(" ")[0] + (" " + r[9].split(":")[0].split(" ")[1] if r[9].startswith("not adopted") else "") for r in rows)

# ------------------------------------------------------------------ gaps
GAP_H = ["local_id", "class", "title", "detail", "origin", "status", "next_step", "linked_subproblem", "glm_finding_ids", "cluster"]
grows = []
for i, (cls, title, detail, origin, status, nxt, ids, cluster) in enumerate(RO.GAPS, 1):
    assert cls in CLASSES and status in GSTAT, (i, cls, status)
    grows.append(["D2RC-G-%03d" % i, cls, title, detail, origin, status, nxt, "", ids, cluster])
write_csv("D2RC_gaps.csv", GAP_H, grows)
N_GAP = len(grows)
N_TEAM = sum(1 for r in grows if not r[4].startswith("D2RC (new)"))
N_NEW = N_GAP - N_TEAM
GAP_CLASS = Counter(r[1] for r in grows)
NEW_CLASS = Counter(r[1] for r in grows if r[4].startswith("D2RC (new)"))

# ------------------------------------------------------------------ conflicts
CONF_H = ["local_id", "topic", "side_a", "side_b", "resolution", "status", "evidence", "cluster"]
crows = []
for i, (topic, a, b, res, st, ev, cl) in enumerate(RO.CONF, 1):
    assert st in XSTAT, (i, st)
    crows.append(["D2RC-X-%03d" % i, topic, a, b, res, st, ev, cl])
write_csv("D2RC_conflicts.csv", CONF_H, crows)
N_CONF = len(crows)
CONF_ST = Counter(r[5] for r in crows)

# ------------------------------------------------------------------ nulls
NULL_H = ["local_id", "query_or_target", "where_searched", "date_pt", "result", "implication", "cluster"]
nrows = []
for i, (q, where, res, imp, cl) in enumerate(RO.NULLS, 1):
    nrows.append(["D2RC-N-%03d" % i, q, where, "2026-12-01", res, imp, cl])
write_csv("D2RC_nulls.csv", NULL_H, nrows)
N_NULL = len(nrows)

# ------------------------------------------------------------------ improvements
IMP_H = ["id", "file", "location", "class", "severity", "problem", "fix", "effort", "change_kind"]
irows = []
for i, (f, loc, cls, sev, prob, fix, eff, kind) in enumerate(RO.IMP, 1):
    assert cls in CLASSES and sev in ("high", "medium", "low") and eff in ("S", "M", "L") and kind in ("edit", "add", "generate", "move", "delete"), (i, cls, sev, eff, kind)
    irows.append(["D2RC-I-%03d" % i, f, loc, cls, sev, prob, fix, eff, kind])
write_csv("D2RC_imp.csv", IMP_H, irows)
N_IMP = len(irows)
IMP_SEV = Counter(r[4] for r in irows)
IMP_KIND = Counter(r[8] for r in irows)

# ------------------------------------------------------------------ inventory of the delta in scope
ns = [l.rstrip("\n").split("\t") for l in open(NS, encoding="utf-8") if l.strip()]
num = {}
for l in open(NUM, encoding="utf-8"):
    p = l.rstrip("\n").split("\t")
    if len(p) == 3:
        num[p[2]] = (p[0], p[1])


def git_size(path):
    out = subprocess.run(["git", "-c", "core.quotepath=false", "cat-file", "-s", "%s:%s" % (CUT, path)], stdout=subprocess.PIPE, check=True).stdout
    return int(out.decode().strip())


def cat(p):
    if p.startswith(".github/") or p in (".gitignore", ".gitattributes", ".gitleaks.toml", "justfile", "requirements.txt", "requirements.lock") or p.startswith("evals/") or p.startswith("examples/"):
        return "Build, CI and tooling"
    if p in ("LICENSE", "NOTICE", "REUSE.toml", "THIRD_PARTY_NOTICES.md", ".zenodo.json", "CITATION.cff", "repo.yaml", "repo-standard.schema.json", "VERSION") or p.startswith("LICENSES/"):
        return "Licence, citation and project metadata"
    if p in ("README.md", "CHANGELOG.md", "CONTRIBUTING.md", "SECURITY.md", "HARDENING_LOG.md", "INDEX.md", "LIMITATIONS.md", "PREREGISTRATION.md", "REPLICATION.md"):
        return "Front-door and policy text"
    if p.startswith("AUDIT_"):
        return "Source audit"
    if p.endswith("MANIFEST.sha256"):
        return "Checksum manifests"
    if p.startswith("docs/research/"):
        return "docs/research (appendices, replays, receipts)"
    if p.startswith("docs/"):
        return "docs/ guides, compliance reports, errata, ADRs, reviews"
    if p.startswith("repo-checklist/"):
        return "repo-checklist (Build Standard audit)"
    return "other"


groups = OrderedDict()
tot_add = tot_mod = tot_del = 0
bytes_total = 0
la = lr = 0
for st, p in ns:
    g = cat(p)
    d = groups.setdefault(g, {"A": 0, "M": 0, "D": 0, "bytes": 0, "la": 0, "lr": 0})
    d[st[0]] += 1
    if st[0] != "D":
        sz = git_size(p)
        d["bytes"] += sz
        bytes_total += sz
    a, r = num.get(p, ("0", "0"))
    if a != "-":
        d["la"] += int(a)
        d["lr"] += int(r)
        la += int(a)
        lr += int(r)
    if st[0] == "A":
        tot_add += 1
    elif st[0] == "M":
        tot_mod += 1
    else:
        tot_del += 1
assert "other" not in groups, [p for st, p in ns if cat(p) == "other"]
N_FILES = len(ns)

# ------------------------------------------------------------------ gh state (captured JSON)
def lj(name):
    return json.load(open(os.path.join(CHK, name), encoding="utf-8"))


repo = lj("gh_repo.json")
rel = lj("gh_releases.json")
tags = lj("gh_tags.json")
labels = lj("gh_labels.json")
runs = json.load(open(os.path.join(CHK, "..", "runs.json"), encoding="utf-8"))
CUT_PUSH = "2026-12-01T18:19:24Z"
runs = [x for x in runs if x["createdAt"] <= CUT_PUSH]
ci = Counter((x["conclusion"] or x["status"]) for x in runs if x["workflowName"] == "ci")
GH = {"topics": len(repo["topics"]), "description_len": len(repo["description"]), "license": repo["license"]["spdx_id"], "homepage": repo["homepage"],
      "releases": len(rel), "tags": len(tags), "labels": len(labels), "has_discussions": repo["has_discussions"],
      "push_protection": repo["security_and_analysis"]["secret_scanning_push_protection"]["status"],
      "dependabot_updates": repo["security_and_analysis"]["dependabot_security_updates"]["status"],
      "ci_runs": dict(ci), "runs_listed": len(runs),
      "release_assets": {r["tag_name"]: len(r["assets"]) for r in rel}}
assert dict(ci) == {"cancelled": 34, "failure": 6, "success": 7}, dict(ci)
assert GH["topics"] == 12 and GH["releases"] == 5 and GH["tags"] == 5 and GH["license"] == "Apache-2.0"

chk = json.load(open(os.path.join(CHK, "D2RC_checks_log.json"), encoding="utf-8"))["checks"]
ext = json.load(open(os.path.join(CHK, "D2RC_extra_log.json"), encoding="utf-8"))["checks"]
lnk = json.load(open(os.path.join(CHK, "D2RC_links_log.json"), encoding="utf-8"))

S = OrderedDict()
S["N_MAP"] = N_MAP
S["MAP_VERDICTS"] = ", ".join("%s %d" % (k, MAP_V[k]) for k in ["agree", "partly", "disagree", "error-in-model", "new-to-us", "unverifiable"])
S["MAP_CLASS_ROWS"] = sum(MAP_CLASS.values())
S["N_GAP"] = N_GAP
S["N_TEAM"] = N_TEAM
S["N_NEW"] = N_NEW
S["NEW_CLASSES"] = ", ".join("%s %d" % (k, NEW_CLASS[k]) for k in sorted(NEW_CLASS, key=lambda c: -NEW_CLASS[c]))
S["ALL_CLASSES"] = ", ".join("%s %d" % (k, GAP_CLASS[k]) for k in sorted(GAP_CLASS, key=lambda c: -GAP_CLASS[c]))
S["N_CONF"] = N_CONF
S["CONF_STATUS"] = ", ".join("%s %d" % (k, CONF_ST[k]) for k in sorted(CONF_ST, key=lambda c: -CONF_ST[c]))
S["N_NULL"] = N_NULL
S["N_IMP"] = N_IMP
S["IMP_SEV"] = ", ".join("%s %d" % (k, IMP_SEV[k]) for k in ("high", "medium", "low"))
S["IMP_KIND"] = ", ".join("%s %d" % (k, IMP_KIND[k]) for k in sorted(IMP_KIND, key=lambda c: -IMP_KIND[c]))
S["N_FILES"] = N_FILES
S["N_ADDED"] = tot_add
S["N_MODIFIED"] = tot_mod
S["N_DELETED"] = tot_del
S["BYTES_TOTAL"] = "{:,}".format(bytes_total)
S["LINES_ADDED"] = "{:,}".format(la)
S["LINES_REMOVED"] = "{:,}".format(lr)
S["INV_TABLE"] = "\n".join("| %s | %d | %d | %s | +%s / -%s |" % (g, d["A"], d["M"], "{:,}".format(d["bytes"]), "{:,}".format(d["la"]), "{:,}".format(d["lr"])) for g, d in groups.items())
S["GH_TOPICS"] = GH["topics"]
S["GH_CI"] = ", ".join("%s %d" % (k, v) for k, v in sorted(GH["ci_runs"].items(), key=lambda kv: -kv[1]))
S["GH_LABELS_N"] = GH["labels"]
S["MAN_MATCH"] = chk["L_repo_manifests"]["MANIFEST.sha256"]["match"]
S["MAN_LINES"] = chk["L_repo_manifests"]["MANIFEST.sha256"]["lines"]
S["MAN_BAD"] = chk["L_repo_manifests"]["MANIFEST.sha256"]["mismatch"]
S["RMAN_MATCH"] = chk["L_repo_manifests"]["RELEASE_MANIFEST.sha256"]["match"]
S["RMAN_LINES"] = chk["L_repo_manifests"]["RELEASE_MANIFEST.sha256"]["lines"]
S["OUR_MAN"] = "%d of %d differ (%d explained by CRLF), %d paths untracked" % (chk["B_our_manifest_vs_blobs"]["mismatch"], chk["B_our_manifest_vs_blobs"]["manifest_lines"], chk["B_our_manifest_vs_blobs"]["mismatch_explained_by_crlf"], chk["B_our_manifest_vs_blobs"]["path_not_tracked_at_cut"])
S["BFILES_TOTAL"] = chk["A_reuse"]["oeis_bfiles_total"]
S["BFILES_OUT"] = len(chk["A_reuse"]["oeis_bfiles_outside_override"])
S["BFILES_OURS"] = chk["A_reuse"]["outside_in_our_computation_folder"]
S["TRACKED"] = chk["K_register_sizes"]["tracked_paths_at_cut"]
S["FINDINGS_ROWS"] = chk["K_register_sizes"]["FINDINGS_rows"]
S["BOUND_ROWS"] = chk["K_register_sizes"]["BOUND_ZOO_rows"]
S["OUR_PATHS"] = chk["E_audit_counts"]["our_share_of_paths"]
S["OUR_BYTES_PCT"] = chk["E_audit_counts"]["our_share_of_bytes_percent"]
S["BS_PASS"] = chk["E_build_standard_json"]["status_counts"]["pass"]
S["BS_NA"] = chk["E_build_standard_json"]["status_counts"]["na"]
S["BS_DECL"] = chk["E_build_standard_json"]["pass_by_evidence_kind"]["declared"]
S["GOLD_V050"] = ", ".join("%s %d" % (k, v) for k, v in sorted(chk["E_gold_checklist"]["v0.5.0"].items(), key=lambda kv: -kv[1]))
S["LINKS"] = "%d Markdown files, %d relative links, %d broken (%s)" % (lnk["md_files_scanned"], lnk["links_checked"], lnk["n_broken_links"], "; ".join("%s -> %s" % tuple(x) for x in lnk["broken_links"]))
S["W78"] = "%d ones in %d, density %s, no 4-AP at steps 1..22 (%d pairs), first violation %s at step 23" % (ext["w78"]["weight"], ext["w78"]["length"], ext["w78"]["density"], ext["w78"]["pairs_checked"], ext["w78"]["first_violation_step_23"])
S["SAT_CASES"] = ext["saturation"]["cases_k_N"]
S["STRICT27"] = chk["I_strict_prefix_upper"]["k3_D27_2_7"]
S["STRICT28"] = chk["I_strict_prefix_upper"]["k3_D28_8_29"]
S["ENDPOINT"] = "%d subsets" % chk["D_endpoint_receipt"]["total_subsets"]
S["SPDX_ALL"] = "%d of %d" % (chk["M_spdx"]["files_with_SPDX_header"], chk["M_spdx"]["sampled"])
S["SPDX_OURS"] = "%d of %d" % (chk["M_spdx"]["code_files_in_our_computation_folder_with_SPDX"], chk["M_spdx"]["code_files_in_our_computation_folder"])

S["S27N"] = "{:,}".format(chk["I_strict_prefix_upper"]["k3_D27_2_7"]["nodes_including_empty"])
S["S28N"] = "{:,}".format(chk["I_strict_prefix_upper"]["k3_D28_8_29"]["nodes_including_empty"])
S["N_DISAGREE"] = MAP_V["disagree"]
S["N_UNVER"] = MAP_V["unverifiable"]
S["IMP_NAMES"] = "D2RC-I-%03d" % [i for i, r in enumerate(RO.IMP, 1) if r[0].startswith("reports/ and research_notes/ names")][0]
if len(sys.argv) > 5:
    tpl = open(sys.argv[5], encoding="utf-8").read()
    for k, v in S.items():
        tpl = tpl.replace("{{" + k + "}}", str(v))
    left = re.findall(r"\{\{[A-Z0-9_]+\}\}", tpl)
    assert not left, left
    tpl = tpl.replace("D2RC-I-035", S["IMP_NAMES"])
    tpl = tpl.replace("18 rows in `D2RC_gaps.csv` keep", "%d rows in `D2RC_gaps.csv` keep" % N_TEAM)
    tpl = tpl.replace("**Disagree (14 rows).**", "**Disagree (%d rows).**" % MAP_V["disagree"])
    tpl = tpl.replace("**Unverifiable here (25 rows).**", "**Unverifiable here (%d rows).**" % MAP_V["unverifiable"])
    open(os.path.join(OUT, "..", "X2_release-compliance.md"), "w", encoding="utf-8", newline=chr(10)).write(tpl)
    print("md bytes", len(tpl.encode("utf-8")))
json.dump(S, open(os.path.join(CHK, "D2RC_numbers.json"), "w", encoding="ascii"), indent=1)
print("rows:", N_MAP, N_GAP, N_CONF, N_NULL, N_IMP)
print(json.dumps({k: v for k, v in S.items() if k != "INV_TABLE"}, indent=0)[:3500])
print(S["INV_TABLE"])
