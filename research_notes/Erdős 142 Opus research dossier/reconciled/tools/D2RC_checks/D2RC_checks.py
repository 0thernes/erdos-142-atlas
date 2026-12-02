# -*- coding: ascii -*-
# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, release-compliance reader), 2026-12-01 PT.
"""D2RC exact checks (own code, Python standard library only, read-only git).

Run from the project root:
    py -3.12 <this file> <out.json> [--heavy]

Every check reads repository content at the cut-off commit CUT through "git show" and
"git ls-tree" (read-only) and recomputes a finite statement that the release, packaging
or docs files of the delta present.  Nothing here concerns the asymptotics of r_k(N):
the mathematical items are bounded-difference (variant), finite-interval or arithmetic
checks.  No file of another team is executed.

Objects.  f_{k,D}(n) = largest number of ones in a binary word of length n with no k
equally spaced ones at any step 1..D;  beta_k(D) = lim f_{k,D}(n)/n.
"""
import hashlib
import json
import re
import subprocess
import sys
import time
from fractions import Fraction as F

CUT = "ee93511a59c48e3d012e2c9e012a917b5d8029d5"
BASE = "d987d4dc2e20fb2fe99de6f43d66ee288b38039f"
NOTES = "research_notes/Erd" + chr(0x151) + "s 142 Opus research dossier"
COMP = "erdos142-opus-computation"


def git(*args):
    return subprocess.run(["git", "-c", "core.quotepath=false"] + list(args),
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True).stdout


_CF = subprocess.Popen(["git", "-c", "core.quotepath=false", "cat-file", "--batch"],
                       stdin=subprocess.PIPE, stdout=subprocess.PIPE)


def blob(path, rev=CUT):
    """Read one blob through a single persistent 'git cat-file --batch' process (read-only)."""
    _CF.stdin.write(("%s:%s" % (rev, path) + chr(10)).encode("utf-8"))
    _CF.stdin.flush()
    head = _CF.stdout.readline().decode("utf-8", "replace").split()
    if len(head) != 3 or head[1] != "blob":
        raise KeyError(path)
    size = int(head[2])
    data = _CF.stdout.read(size)
    _CF.stdout.read(1)
    return data


def tree(rev=CUT):
    return git("ls-tree", "-r", "--name-only", "-z", rev).decode("utf-8").split("\0")[:-1]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def periodic_ok(residues, period, k, dmax):
    """True iff the periodic set (residues mod period) has no k equally spaced members
    at any step 1..dmax (wrap-around included, as for the periodic infinite word)."""
    s = set(r % period for r in residues)
    for d in range(1, dmax + 1):
        for a in s:
            if all(((a + j * d) % period) in s for j in range(1, k)):
                return False
    return True


def ones(word):
    return [i for i, c in enumerate(word) if c == "1"]


def strict_prefix(k, D, a, b, node_cap, time_cap):
    """Enumerate legal words all of whose nonempty prefixes have b*ones - a*len > 0.
    If the enumeration completes with maximum excess H, then b*f_{k,D}(n) <= a*n + H
    for every n (strip a nonempty prefix of excess <= 0; the suffix is legal)."""
    t0 = time.time()
    span = (k - 1) * D
    mask = (1 << span) - 1
    lowmask = (1 << D) - 1
    nodes, maxexc = 1, 0
    by_len = {0: 1}
    stack = [(0, 0, 0)]
    gain = b - a
    ticks = 0
    while stack:
        w, exc, n = stack.pop()
        e0 = exc - a
        if e0 > 0:
            nodes += 1
            by_len[n + 1] = by_len.get(n + 1, 0) + 1
            stack.append(((w << 1) & mask, e0, n + 1))
        lo = w & lowmask
        legal = True
        while lo:
            lsb = lo & -lo
            d = lsb.bit_length()
            ok = True
            for j in range(2, k):
                if not (w >> (j * d - 1)) & 1:
                    ok = False
                    break
            if ok:
                legal = False
                break
            lo ^= lsb
        if legal:
            e1 = exc + gain
            nodes += 1
            by_len[n + 1] = by_len.get(n + 1, 0) + 1
            if e1 > maxexc:
                maxexc = e1
            stack.append((((w << 1) | 1) & mask, e1, n + 1))
        ticks += 1
        if (ticks & 0xFFFF) == 0 and (nodes > node_cap or time.time() - t0 > time_cap):
            return {"complete": False, "nodes": nodes, "max_excess_so_far": maxexc,
                    "seconds": round(time.time() - t0, 2)}
    ml = max(by_len)
    return {"complete": True, "nodes_including_empty": nodes, "max_excess": maxexc,
            "max_length": ml, "words_at_max_length": by_len[ml],
            "seconds": round(time.time() - t0, 2)}


def brute_small(n, k):
    """All subsets of {0..n-1}: number with no k-term AP, the maximum size, its multiplicity."""
    edges = []
    for d in range(1, n):
        for s in range(n):
            if s + (k - 1) * d < n:
                edges.append(sum(1 << (s + j * d) for j in range(k)))
    best = opt = total = 0
    for m in range(1 << n):
        if any(m & e == e for e in edges):
            continue
        total += 1
        c = bin(m).count("1")
        if c > best:
            best, opt = c, 1
        elif c == best:
            opt += 1
    return [n, k, 1 << n, total, best, opt]


def cyclic_k_free(p, k, target):
    """Depth-first search for a subset of Z_p of size `target`, containing 0, with no k
    equally spaced members at any step 1..p-1 (wrap-around).  Returns a sorted list or None."""
    through = [[] for _ in range(p)]
    seen = set()
    for d in range(1, p):
        for a in range(p):
            pts = frozenset((a + j * d) % p for j in range(k))
            if pts in seen:
                continue
            seen.add(pts)
            m = sum(1 << x for x in pts)
            for x in pts:
                through[x].append(m)
    found = []

    def rec(x, cur, size):
        if found:
            return
        if size == target:
            found.append(cur)
            return
        for y in range(x, p):
            if size + (p - y) < target:
                break
            new = cur | (1 << y)
            if all(new & m != m for m in through[y]):
                rec(y + 1, new, size + 1)
                if found:
                    return

    rec(1, 1, 1)
    if not found:
        return None
    return [i for i in range(p) if (found[0] >> i) & 1]


def bfile(path):
    d = {}
    for line in blob(path).decode("utf-8", "replace").splitlines():
        p = line.split()
        if len(p) >= 2 and not line.startswith("#") and p[0].lstrip("-").isdigit():
            d[int(p[0])] = int(p[1])
    return d


def main():
    out_path = sys.argv[1]
    heavy = "--heavy" in sys.argv
    R = {"script": "reconciled/tools/d2rc_checks/D2RC_checks.py", "cut": CUT, "base": BASE,
         "python": sys.version.split()[0], "heavy": heavy, "checks": {}}
    C = R["checks"]
    files = tree()
    fileset = set(files)

    # A. Licensing: REUSE.toml identifiers against LICENSES/, OEIS b-files against overrides
    reuse = blob("REUSE.toml").decode("utf-8")
    spdx = sorted(set(re.findall(r'SPDX-License-Identifier\s*=\s*"([^"]+)"', reuse)))
    lic_files = sorted(f for f in files if f.startswith("LICENSES/"))
    missing = [s for s in spdx if not any(f.startswith("LICENSES/" + s + ".") for f in lic_files)]
    bfiles = sorted(f for f in files if re.search(r"(^|/)b\d{6}\.txt$", f))
    override = "erdos142-opus-computation/cross_model_audit/oeis_downloads/"
    b_out = [f for f in bfiles if not f.startswith(override)]
    third = sorted(f for f in files if "pollard" in f.lower())
    C["A_reuse"] = {
        "spdx_ids_in_REUSE_toml": spdx, "files_in_LICENSES": lic_files,
        "spdx_ids_without_LICENSES_file": missing,
        "oeis_bfiles_total": len(bfiles),
        "oeis_bfiles_inside_override": len(bfiles) - len(b_out),
        "oeis_bfiles_outside_override": b_out,
        "outside_in_our_computation_folder": sum(f.startswith(COMP + "/") for f in b_out),
        "outside_in_opus_dossier": sum(f.startswith("opus-dossier/") for f in b_out),
        "pollard_files": third,
        "pollard_files_named_in_REUSE_toml": [f for f in third if f in reuse]}
    assert missing == ["Apache-2.0", "CC-BY-4.0", "CC-BY-SA-4.0"], missing

    # B. Our manifest against the published (LF-normalised) blobs
    man = blob(NOTES + "/MANIFEST.sha256").decode("utf-8")
    ok = bad = absent = 0
    bad_rows, bad_ext = [], {}
    for line in man.splitlines():
        m = re.match(r"^([0-9a-f]{64})\s+\*?(.+)$", line)
        if not m:
            continue
        digest, path = m.group(1), m.group(2)
        if path not in fileset:
            absent += 1
            continue
        b = blob(path)
        if sha(b) == digest:
            ok += 1
        else:
            bad += 1
            ext = path.rsplit(".", 1)[-1].lower()
            bad_ext[ext] = bad_ext.get(ext, 0) + 1
            crlf = sha(b.replace(b"\n", b"\r\n")) == digest
            bad_rows.append([path.replace(NOTES, "<notes>"), crlf])
    C["B_our_manifest_vs_blobs"] = {
        "manifest_lines": len(man.splitlines()), "match": ok, "mismatch": bad,
        "path_not_tracked_at_cut": absent, "mismatch_by_extension": bad_ext,
        "mismatch_explained_by_crlf": sum(1 for r in bad_rows if r[1]),
        "mismatch_sample": bad_rows[:12]}

    # C. Their data manifest against the blobs at the cut-off
    dm = blob("data/MANIFEST.sha256").decode("utf-8")
    d_ok = d_bad = 0
    empties = []
    for line in dm.splitlines():
        digest, path = line.split(None, 1)
        path = path.strip().replace("../", "")
        b = blob(path)
        if sha(b) == digest:
            d_ok += 1
        else:
            d_bad += 1
        if len(b) == 0:
            empties.append(path)
    C["C_data_manifest"] = {"entries": d_ok + d_bad, "match": d_ok, "mismatch": d_bad,
                            "zero_byte_entries": empties}

    # D. Receipt digest of the endpoint experiment, its table, the opposite-regime rule
    rec = json.loads(blob("docs/research/execution.json"))
    esk = blob("docs/research/endpoint.esk")
    table = [brute_small(n, k) for (n, k) in [(7, 4), (9, 5), (11, 6), (15, 8)]]
    C["D_endpoint_receipt"] = {
        "program_sha256_in_receipt": rec["program_sha256"],
        "sha256_of_committed_endpoint_esk_LF": sha(esk),
        "sha256_CRLF": sha(esk.replace(b"\n", b"\r\n")),
        "match": rec["program_sha256"] in (sha(esk), sha(esk.replace(b"\n", b"\r\n"))),
        "own_table": table, "table_equals_receipt": table == rec["cases"],
        "total_subsets": sum(r[2] for r in table)}
    assert table == rec["cases"] and sum(r[2] for r in table) == rec["total_subsets"] == 35456
    opp = []
    for k in range(3, 8):
        for n in range(k, 2 * k):
            got = brute_small(n, k)[4]
            want = n - 2 if (n == 2 * k - 1 and k % 2 == 0) else n - 1
            opp.append([k, n, got, want])
    C["D_opposite_regime"] = {"range": "3<=k<=7, k<=N<=2k-1", "cases": len(opp),
                              "all_match_claim": all(g == w for _, _, g, w in opp)}
    assert C["D_opposite_regime"]["all_match_claim"]

    # E. Counts printed in the audit files
    inv = blob("AUDIT_INVENTORY.csv").decode("utf-8").splitlines()
    review = blob("AUDIT_REVIEW.md").decode("utf-8")
    src = re.search(r"Source: ([0-9a-f]{40})", review).group(1)
    n_src = len(tree(src))
    cover = review.split("## Coverage by folder")[1].split("## Coverage by check")[0]
    folder_rows = re.findall(r"^\| ([^|]+) \| ([\d,]+) \| ([\d,]+) \| ([\d,]+) \|$", cover, re.M)
    fsum = sum(int(r[1].replace(",", "")) for r in folder_rows)
    bsum = sum(int(r[2].replace(",", "")) for r in folder_rows)
    ours = {r[0].strip(): int(r[1].replace(",", "")) for r in folder_rows
            if r[0].strip() in ("erdos142-opus-computation", "research_notes", "reports")}
    oursb = {r[0].strip(): int(r[2].replace(",", "")) for r in folder_rows
             if r[0].strip() in ("erdos142-opus-computation", "research_notes", "reports")}
    C["E_audit_counts"] = {
        "inventory_rows": len(inv) - 1, "source_revision": src,
        "tracked_paths_at_source_revision": n_src, "tracked_paths_at_cut": len(files),
        "folder_table_path_sum": fsum, "folder_table_byte_sum": bsum,
        "our_three_folders_paths": ours, "our_three_folders_bytes": oursb,
        "our_share_of_paths": "%d/%d" % (sum(ours.values()), fsum),
        "our_share_of_bytes_percent": round(100.0 * sum(oursb.values()) / bsum, 1)}
    comp = json.loads(blob("docs/BUILD_STANDARD_AUDIT.json"))
    items = comp.get("items", comp) if isinstance(comp, dict) else comp
    if isinstance(items, dict):
        items = list(items.values())
    st, kind = {}, {}
    for it in items:
        s = str(it.get("status") or it.get("result"))
        st[s] = st.get(s, 0) + 1
        if s == "pass":
            kk = "declared" if str(it.get("detail") or "").startswith("declared") else "auto"
            kind[kk] = kind.get(kk, 0) + 1
    C["E_build_standard_json"] = {"status_counts": st, "pass_by_evidence_kind": kind}
    grok = blob("docs/GROK_COMPLIANCE_REPORT.md").decode("utf-8")
    partb = grok.split("## Part B.")[1].split("Count at v0.4.0")[0]
    col = {"v0.3.7": {}, "v0.4.0": {}, "v0.5.0": {}}
    for line in partb.splitlines():
        cells = [c.strip() for c in line.split("|")]
        if len(cells) >= 7 and cells[1].isdigit():
            for name, i in (("v0.3.7", 3), ("v0.4.0", 4), ("v0.5.0", 5)):
                key = cells[i].replace(chr(0x2190), "").strip().split(" ")[0]
                col[name][key] = col[name].get(key, 0) + 1
    C["E_gold_checklist"] = col
    assert col["v0.4.0"] == {"partial": 11, "no": 11, "yes": 16, "unknown": 1, "n/a": 4}, col["v0.4.0"]

    # F. Version and date labels across packaging files
    cff = blob("CITATION.cff").decode("utf-8")
    chg = blob("CHANGELOG.md").decode("utf-8")
    C["F_versions"] = {
        "VERSION": blob("VERSION").decode().strip(),
        "CITATION_version": re.search(r'^version: "([^"]+)"', cff, re.M).group(1),
        "CITATION_date_released": re.search(r'^date-released: "([^"]+)"', cff, re.M).group(1),
        "CHANGELOG_headings": re.findall(r"^## (.+)$", chg, re.M)[:6],
        "INDEX_mentions_of_0.1.0": len(re.findall(r"0\.1\.0", blob("INDEX.md").decode("utf-8"))),
        "docs_index_paper_series_label": re.search(
            r"Paper series \(([^)]+)\)", blob("docs/index.md").decode("utf-8")).group(1),
        "docs_verification_declared_at": re.search(
            r"at (v[\d.]+) \(written", blob("docs/verification.md").decode("utf-8")).group(1),
        "data_dictionary_rowcounts_at": re.search(
            r"Row counts are at (v[\d.]+)", blob("docs/DATA_DICTIONARY.md").decode("utf-8")).group(1),
        "grok_compliance_title_version": re.search(
            r"atlas (v[\d.]+)", grok.splitlines()[0]).group(1),
        "llms_txt_findings": re.search(r"(\d+) findings", blob("llms.txt").decode("utf-8")).group(1),
        "audit_review_findings_bounds": list(re.search(r"(\d+) findings and (\d+) bounds", review).groups())}

    # G. Frontier arithmetic printed in README / ATLAS_ABSTRACT / SCIENTIFIC_REVIEW / LIMITATIONS
    A = {}
    rz = {3: 17, 4: 8, 5: 5}                 # last printed Raff-Zeilberger cutoff (arXiv:0907.2831v2 p.2)
    now = {3: 51, 4: 26, 5: 24}              # README front table, ATLAS_ABSTRACT.md
    before = {3: 51, 4: 21, 5: 24}           # LIMITATIONS.md wording
    A["entries_beyond_RZ_with_k4_to_26"] = sum(now[k] - rz[k] for k in rz)
    A["entries_beyond_RZ_with_k4_to_21"] = sum(before[k] - rz[k] for k in rz)
    assert A["entries_beyond_RZ_with_k4_to_26"] == 71 and A["entries_beyond_RZ_with_k4_to_21"] == 66
    readme = blob("README.md").decode("utf-8")
    A["README_says_66_entries"] = "66 exact cutoff entries" in readme
    A["README_says_k4_exact_through_26"] = "exact through $D=26$" in readme
    A["ATLAS_ABSTRACT_says_71"] = "71 entries" in blob("docs/research/ATLAS_ABSTRACT.md").decode("utf-8")
    A["LIMITATIONS_says_21_for_four_terms"] = "21 for four terms" in blob("LIMITATIONS.md").decode("utf-8")
    assert F(16, 39) - F(11, 27) == F(1, 351) and F(56, 177) - F(6, 19) == F(2, 3363)
    assert F(11, 48) - F(14, 65) == F(43, 3120) and F(4, 17) - F(3, 13) == F(1, 221)
    A["16/39-11/27"], A["56/177-6/19"] = str(F(16, 39) - F(11, 27)), str(F(56, 177) - F(6, 19))
    A["11/48-14/65"], A["4/17-3/13"] = str(F(11, 48) - F(14, 65)), str(F(4, 17) - F(3, 13))
    A["chain_11/27<16/39<23/55<18/43<13/31<7/16"] = (
        F(11, 27) < F(16, 39) < F(23, 55) < F(18, 43) < F(13, 31) < F(7, 16))
    A["14/65<11/48<3/13"] = F(14, 65) < F(11, 48) < F(3, 13)
    A["5/9<5/8<16/25"] = F(5, 9) < F(5, 8) < F(16, 25)
    assert A["chain_11/27<16/39<23/55<18/43<13/31<7/16"] and A["14/65<11/48<3/13"] and A["5/9<5/8<16/25"]
    assert F(123372457, 10 ** 7) / 26 == F(9490189, 20000000) == F(47450945, 10 ** 8)
    A["U26_over_26"] = str(F(123372457, 10 ** 7) / 26)
    A["109452849/230000000"] = "%.10f" % float(F(109452849, 230000000))
    A["lasserre_N23_bound_below_0.404"] = F(46363623121702599, 115 * 10 ** 15) < F(404, 1000)
    A["N74_logconcavity_gap"] = 79166 * 1 - 278 * 278
    assert A["lasserre_N23_bound_below_0.404"] and A["N74_logconcavity_gap"] == 1882
    assert 2 ** 37 == 137438953472 and 2 ** 34 == 17179869184 and 2 ** 35 == 34359738368
    A["cantor_return_probability"] = "%.6f" % float(F(61024094993, 137438953472))
    C["G_arithmetic"] = A

    # H. Witness words printed in docs/research/SCIENTIFIC_REVIEW.md (lower bounds, variant)
    W = {}
    w52 = [0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43]
    w65 = [0, 3, 11, 12, 16, 23, 27, 28, 36, 39, 41, 47, 57, 63]
    w8 = [0, 1, 3, 4, 9, 10, 12, 13]
    p27 = ones("000001011010001000010000011")
    p25 = ones("1110110101111011110001001")
    s19 = [x for x in range(1, 20) if x not in (5, 10, 15)]
    free19 = not any(all((a0 + j * d) in s19 for j in range(5))
                     for d in range(1, 5) for a0 in range(1, 20))
    W["k3_p52"] = [str(F(len(w52), 52)), periodic_ok(w52, 52, 3, 51), periodic_ok(w52, 52, 3, 52), 52 * 51]
    W["k3_p65"] = [str(F(len(w65), 65)), periodic_ok(w65, 65, 3, 64), periodic_ok(w65, 65, 3, 65)]
    W["k3_p28_p29"] = [periodic_ok(w8, 28, 3, 27), periodic_ok(w8, 29, 3, 28)]
    W["k3_p27"] = [len(p27), periodic_ok(p27, 27, 3, 26), periodic_ok(p27, 27, 3, 27)]
    W["k5_p25"] = [len(p25), periodic_ok(p25, 25, 5, 24), periodic_ok(p25, 25, 5, 25)]
    W["k5_interval19"] = [len(s19), free19, 25 * len(s19) - 16 * 19]
    assert W["k3_p52"] == ["3/13", True, False, 2652] and W["k3_p65"] == ["14/65", True, False]
    assert W["k3_p28_p29"] == [True, True] and W["k3_p27"] == [8, True, False]
    assert W["k5_p25"] == [16, True, False] and W["k5_interval19"] == [16, True, 96]
    t0 = time.time()
    s27 = cyclic_k_free(27, 4, 11)
    W["k4_Z27_weight11_own_search"] = s27
    W["k4_Z27_weight11_free_1_26"] = bool(s27) and periodic_ok(s27, 27, 4, 26)
    W["k4_Z27_search_seconds"] = round(time.time() - t0, 2)
    assert W["k4_Z27_weight11_free_1_26"]
    C["H_witnesses"] = W

    # I. Upper bounds by strict-positive-prefix enumeration (own implementation, variant)
    cases = [("k3_D27_2_7", 3, 27, 2, 7, 30), ("k3_D28_8_29", 3, 28, 8, 29, 136)]
    if heavy:
        cases += [("k3_D29_10_37", 3, 29, 10, 37, 182), ("k5_D7_16_25", 5, 7, 16, 25, 96)]
    U = {}
    for name, k, D, a, b, want in cases:
        r = strict_prefix(k, D, a, b, node_cap=80000000, time_cap=240)
        r.update({"k": k, "D": D, "target": "%d/%d" % (a, b), "constant_in_docs": want})
        U[name] = r
        sys.stderr.write("%s %s\n" % (name, json.dumps(r, sort_keys=True)))
        sys.stderr.flush()
    u27, u28 = U["k3_D27_2_7"], U["k3_D28_8_29"]
    assert u27["complete"] and [u27["nodes_including_empty"], u27["max_excess"], u27["max_length"],
                                u27["words_at_max_length"]] == [79685, 30, 62, 1]
    assert u28["complete"] and [u28["nodes_including_empty"], u28["max_excess"], u28["max_length"],
                                u28["words_at_max_length"]] == [285079, 136, 68, 3]
    C["I_strict_prefix_upper"] = U

    # J. OEIS data held in our own folder (CC BY-SA 4.0, The OEIS Foundation) against statements
    O = {}
    a2 = bfile(COMP + "/data/oeis/b003002.txt")
    cnt = bfile(COMP + "/data/oeis/b262347.txt")
    O["A003002_extent"] = [min(a2), max(a2)]
    O["A003002_at_100_123_150_211"] = [a2[100], a2[123], a2[150], a2[211]]
    assert O["A003002_at_100_123_150_211"] == [27, 32, 35, 43]
    for name in ("b003003", "b003004", "b003005"):
        d = bfile(COMP + "/data/oeis/%s.txt" % name)
        O[name + "_extent_and_last_value"] = [min(d), max(d), d[max(d)]]
    O["A262347_extent"] = [min(cnt), max(cnt)]
    O["A262347_at_45_and_r3_45"] = [cnt[45], a2[45]]
    assert O["A262347_at_45_and_r3_45"] == [99, 16]
    cyc = bfile(COMP + "/delta_d2rb/oeis/b304884.txt")
    O["A304884_extent"] = [min(cyc), max(cyc)]
    O["A304884_at_19_and_max_ratio_13_to_end"] = [cyc.get(19), str(max(F(cyc[n], n) for n in cyc if n >= 13))]
    tri = [int(l.split()[1]) for l in blob(COMP + "/delta_d2rb/oeis/b334187.txt").decode(
        "utf-8", "replace").splitlines() if l.strip() and not l.startswith("#")]
    r3 = dict(a2)
    r3.setdefault(0, 0)
    best = None
    for first in (0, 1):                      # try both conventions for the first row index
        rows, pos, n = {}, 0, first
        while pos < len(tri) and n in r3 and pos + r3[n] + 1 <= len(tri):
            rows[n] = tri[pos:pos + r3[n] + 1]
            pos += r3[n] + 1
            n += 1
        okrow = all(rows[m][0] == 1 and (m < 1 or rows[m][1] == m) for m in rows)
        if okrow and (best is None or len(rows) > len(best[0])):
            best = (rows, pos, first)
    rows, pos, first = best
    O["A334187_values_in_bfile"] = len(tri)
    O["A334187_rows_parsed"] = [min(rows), max(rows)]
    O["A334187_unparsed_tail_values"] = len(tri) - pos
    O["A334187_values_in_rows_up_to_70"] = sum(len(rows[m]) for m in rows if m <= 70)
    O["A334187_logconcavity_failures"] = [[m, j] for m in sorted(rows) for j in range(1, len(rows[m]) - 1)
                                          if rows[m][j] ** 2 < rows[m][j - 1] * rows[m][j + 1]]
    O["A334187_top_coefficient_equals_A262347"] = all(rows[m][-1] == cnt[m] for m in rows if m in cnt)
    C["J_oeis"] = O


    # K. Register sizes and stale counts in packaging text (read-only)
    def nrows(path, delim):
        return len(blob(path).decode("utf-8", "replace").splitlines()) - 1
    K = {"FINDINGS_rows": nrows("FINDINGS.tsv", "	"), "BOUND_ZOO_rows": nrows("BOUND_ZOO.csv", ","),
         "ZONES_rows": nrows("ZONES.csv", ","), "PORTALS_rows": nrows("PORTALS.csv", ","),
         "tracked_paths_at_cut": len(files),
         "llms_txt_text": re.findall(r"(\d+) (findings|bounds|lenses|domains)", blob("llms.txt").decode("utf-8")),
         "INDEX_ZONES_PORTALS_text": re.findall(r"`(ZONES|PORTALS)\.csv` \| (\d+)", blob("INDEX.md").decode("utf-8"))}
    C["K_register_sizes"] = K

    # L. MANIFEST.sha256 and RELEASE_MANIFEST.sha256 against blobs at the cut
    L = {}
    for mname in ("MANIFEST.sha256", "RELEASE_MANIFEST.sha256", "white-paper/MANIFEST.sha256"):
        if mname not in fileset:
            L[mname] = "not tracked"
            continue
        txt = blob(mname).decode("utf-8", "replace")
        ok = bad = absent = 0
        bad_list = []
        for line in txt.splitlines():
            m = re.match(r"^([0-9a-f]{64})\s+\*?(.+)$", line)
            if not m:
                continue
            path = m.group(2)
            if mname.startswith("white-paper/"):
                path = "white-paper/" + path
            if path not in fileset:
                absent += 1
                continue
            if sha(blob(path)) == m.group(1):
                ok += 1
            else:
                bad += 1
                bad_list.append(path)
        L[mname] = {"lines": len(txt.splitlines()), "match": ok, "mismatch": bad, "not_tracked": absent,
                    "mismatch_sample": bad_list[:8]}
    C["L_repo_manifests"] = L

    # M. SPDX header counts in tracked text files claimed to carry them
    M = {"files_with_SPDX_header": 0, "sampled": 0}
    pys = [f for f in files if f.endswith((".py", ".cpp", ".c", ".rs", ".lean", ".sh", ".yml"))]
    for f in pys:
        head = blob(f)[:600].decode("utf-8", "replace")
        M["sampled"] += 1
        if "SPDX-License-Identifier" in head:
            M["files_with_SPDX_header"] += 1
    M["code_files_in_our_computation_folder_with_SPDX"] = sum(
        1 for f in pys if f.startswith(COMP + "/") and "SPDX-License-Identifier" in blob(f)[:600].decode("utf-8", "replace"))
    M["code_files_in_our_computation_folder"] = sum(1 for f in pys if f.startswith(COMP + "/"))
    C["M_spdx"] = M

    with open(out_path, "w", encoding="ascii") as f:
        json.dump(R, f, indent=1, sort_keys=True)
    print("WROTE", out_path)


main()
