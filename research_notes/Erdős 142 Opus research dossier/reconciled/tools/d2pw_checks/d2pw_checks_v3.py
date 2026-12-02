# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-white), 2026-12-01 PT.
#
# d2pw_checks_v3.py - second batch of small exact checks of claims printed in white-paper/,
# papers/local-density/ and seats/astra-audit-white-paper/ (delta BASE d987d4dc2e .. CUT ee93511a59).
# Reads files ONLY through read-only "git show / cat-file" at CUT. Imports nothing from another team.
# Standard library only; integers and Fractions; plain ASCII.
# Usage:  py -3.12 d2pw_checks_v3.py <repo_root> <oeis_dir> <out.json>
import hashlib, json, re, subprocess, sys, time, zipfile, io
from fractions import Fraction as F
from itertools import combinations
from math import log
from pathlib import Path
from urllib.parse import unquote

REPO = Path(sys.argv[1])
OEIS = Path(sys.argv[2])
CUT = "ee93511a59"
LOG = {"_banner": "AI-assisted working document, not peer-reviewed.",
       "_author": "Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-white), 2026-12-01 PT.",
       "script": "d2pw_checks_v3.py", "cut": CUT, "python": sys.version.split()[0], "sections": {}}


def git_bytes(*args):
    return subprocess.run(["git", "-C", str(REPO), "-c", "core.quotepath=false", *args], capture_output=True, check=True).stdout


def blob(path, rev=CUT):
    return git_bytes("show", f"{rev}:{path}")


def sha(b):
    return hashlib.sha256(b).hexdigest()


def read_b(p):
    out = {}
    for line in Path(p).read_text(encoding="utf-8").splitlines():
        t = line.split()
        if len(t) == 2 and t[0].lstrip("-").isdigit():
            out[int(t[0])] = int(t[1])
    return out


SECTIONS = {}


def section(fn):
    SECTIONS[fn.__name__] = fn
    return fn


@section
def appM_blocks(out):
    """Appendix M claims SA_R2(N) < N/2 for every N >= 57 using three 19-blocks and the remark that
    max_{r<=18}(SA_R2(r) - r/2) = 1. Recompute with ONLY the paper's own table (Section 2 of App. M)."""
    ub = {1: F(1), 2: F(2), 3: F(2), 4: F(3), 5: F(4), 6: F(4), 7: F(4), 8: F(4), 9: F(5),
          10: F(137, 27), 11: F(6), 12: F(6083721, 1000000), 13: F(7), 14: F(8), 15: F(8),
          16: F(8000009, 1000000), 17: F(20715833, 2500000), 18: F(43538257, 5000000),
          19: F(22829073, 2500000)}
    # lower bounds on SA_R2(n): the integral optimum r_3(n) is feasible, so SA_R2(n) >= r_3(n)
    r3 = read_b(OEIS / "b003002.txt")
    exc = {n: ub[n] - F(n, 2) for n in ub}
    low_exc = {n: F(r3[n]) - F(n, 2) for n in ub}
    out["max_excess_upper_table"] = [str(max(exc.values())), max(exc, key=exc.get)]
    out["max_excess_lower_from_r3"] = [str(max(low_exc.values())), max(low_exc, key=low_exc.get)]
    out["claim_max_excess_equals_1_is_false"] = max(low_exc.values()) > 1
    # DP over subadditivity: best[N] = min sum of block bounds with blocks 1..19
    M = 400
    best = [None] * (M + 1)
    best[0] = F(0)
    for n in range(1, M + 1):
        cands = [best[n - b] + ub[b] for b in ub if b <= n and best[n - b] is not None]
        best[n] = min(cands)
    below = {n: best[n] < F(n, 2) for n in range(1, M + 1)}
    fails_ge_20 = [n for n in range(20, M + 1) if not below[n]]
    out["first_n_with_bound_below_half"] = [n for n in range(1, M + 1) if below[n]][:6]
    out["fail_N_between_20_and_400_using_only_table_blocks"] = fails_ge_20
    out["fail_N_ge_57"] = [n for n in fails_ge_20 if n >= 57]
    out["bound_at_62"] = [str(best[62]), float(best[62]), "half=31"]
    out["claim_every_N_ge_57_strictly_below_half_follows_from_table_blocks"] = not out["fail_N_ge_57"]
    out["last_failing_N_up_to_400"] = fails_ge_20[-1] if fails_ge_20 else None


@section
def sec8_pair_completions(out):
    """Atlas section 8.1: 'each pair has at most k-1 completions'. For k=3 a pair (a,b) completes to a
    3-AP with a third point x in {2a-b, (a+b)/2, 2b-a}: up to three, not k-1 = 2."""
    N = 60
    best = {}
    for a, b in combinations(range(1, N + 1), 2):
        xs = set()
        for x in (2 * a - b, 2 * b - a):
            if 1 <= x <= N:
                xs.add(x)
        if (a + b) % 2 == 0:
            xs.add((a + b) // 2)
        best[(a, b)] = len(xs)
    mx = max(best.values())
    ex = [p for p, v in best.items() if v == mx][:3]
    out["k3_max_completions_per_pair_in_[1,60]"] = mx
    out["examples"] = [list(e) for e in ex]
    out["claim_at_most_k_minus_1_equals_2_is_false"] = mx > 2
    out["appendix_O_says_codegree_at_most_three"] = True


@section
def integrity(out):
    """White-paper pack and local-density edition: recompute SHA-256 of every file at CUT and compare to
    the manifests and to the INDEX table; compare ZIP members with the files."""
    wp = "white-paper"
    mani = {}
    for ln in blob(f"{wp}/MANIFEST.sha256").decode("utf-8").splitlines():
        if ln.strip():
            h, n = ln.split(None, 1)
            mani[n.strip().lstrip("*")] = h
    res = {"manifest_entries": len(mani), "mismatch": [], "missing_file": [], "not_in_manifest": []}
    listed = [p.split("/", 1)[1] for p in git_bytes("ls-tree", "-r", "--name-only", CUT, "--", wp).decode().split("\n") if p]
    for n, h in mani.items():
        if n not in listed:
            res["missing_file"].append(n)
            continue
        if sha(blob(f"{wp}/{n}")) != h:
            res["mismatch"].append(n)
    res["not_in_manifest"] = [n for n in listed if n not in mani and n != "MANIFEST.sha256"]
    # INDEX first-16 digests
    idx = blob(f"{wp}/INDEX.md").decode("utf-8")
    bad_idx = []
    for m in re.finditer(r"\[(ERDOS_142_ATLAS\.\w+)\]\([^)]*\) \| ([\d,]+) \| `([0-9a-f]{16})`", idx):
        n, size, h16 = m.group(1), int(m.group(2).replace(",", "")), m.group(3)
        b = blob(f"{wp}/{n}")
        if len(b) != size or sha(b)[:16] != h16:
            bad_idx.append(n)
    res["index_table_mismatch"] = bad_idx
    # ZIP members
    zb = blob(f"{wp}/ERDOS_142_ATLAS.zip")
    z = zipfile.ZipFile(io.BytesIO(zb))
    zres = {"members": len(z.namelist()), "member_differs_from_file": [], "member_not_in_repo": []}
    for info in z.infolist():
        base = info.filename.split("/")[-1]
        if not base:
            continue
        if base in listed:
            if sha(z.read(info)) != sha(blob(f"{wp}/{base}")):
                zres["member_differs_from_file"].append(base)
        else:
            zres["member_not_in_repo"].append(info.filename)
    zres["files_not_in_zip"] = [n for n in listed if n not in {i.filename.split('/')[-1] for i in z.infolist()}]
    res["zip"] = zres
    # local-density
    ld = "papers/local-density"
    for mname in ("MANIFEST.sha256", "RELEASE_MANIFEST.sha256"):
        mm, bad, miss = {}, [], []
        for ln in blob(f"{ld}/{mname}").decode("utf-8").splitlines():
            if ln.strip():
                h, n = ln.split(None, 1)
                mm[n.strip().lstrip("*")] = h
        for n, h in mm.items():
            try:
                if sha(blob(f"{ld}/{n}")) != h:
                    bad.append(n)
            except subprocess.CalledProcessError:
                miss.append(n)
        res[f"ld_{mname}"] = {"entries": len(mm), "mismatch": bad, "missing": miss}
    zl = zipfile.ZipFile(io.BytesIO(blob(f"{ld}/ERDOS_142_WHITE_PAPER.zip")))
    ldz = {"members": len(zl.namelist()), "differs": [], "extra": []}
    for info in zl.infolist():
        base = info.filename.split("/")[-1]
        if not base:
            continue
        try:
            if sha(zl.read(info)) != sha(blob(f"{ld}/{base}")):
                ldz["differs"].append(base)
        except subprocess.CalledProcessError:
            ldz["extra"].append(info.filename)
    res["ld_zip"] = ldz
    out.update(res)


@section
def pinned_link_audit(out):
    """Every github.com/0thernes/erdos-142-atlas blob/tree link with a pinned sha in the three papers:
    does <sha>:<path> exist in the local object database? (read-only git cat-file)"""
    docs = {"white-paper/ERDOS_142_ATLAS.md": None, "papers/local-density/ERDOS_142_WHITE_PAPER.md": None,
            "seats/astra-audit-white-paper/white-paper.md": None}
    rx = re.compile(r"https://github\.com/0thernes/erdos-142-atlas/(blob|tree)/([0-9a-f]{7,40})/([^)\s>\]#]+)")
    tot, miss, shaless = 0, [], 0
    per = {}
    seen = set()
    for d in docs:
        text = blob(d).decode("utf-8")
        k = 0
        for m in rx.finditer(text):
            kind, rev, path = m.groups()
            path = unquote(path)
            key = (rev, path)
            k += 1
            if key in seen:
                continue
            seen.add(key)
            tot += 1
            r = subprocess.run(["git", "-C", str(REPO), "cat-file", "-e", f"{rev}:{path}"], capture_output=True)
            if r.returncode != 0:
                miss.append([d.split("/")[-1], rev[:10], path])
        per[d] = k
    out["links_per_doc"] = per
    out["distinct_pinned_links_checked"] = tot
    out["missing_in_local_history"] = miss
    out["missing_count"] = len(miss)
    # relative links in the Astra audit paper
    rel = re.findall(r"\]\((\.\./[^)#\s]+|<\.\./[^>]+>)\)", blob("seats/astra-audit-white-paper/white-paper.md").decode())
    ok, bad = 0, []
    base = "seats/astra-audit-white-paper"
    for r in rel:
        r = r.strip("<>")
        parts = (base + "/" + r).split("/")
        stack = []
        for p in parts:
            if p == "..":
                stack.pop()
            elif p and p != ".":
                stack.append(p)
        pth = "/".join(stack)
        rr = subprocess.run(["git", "-C", str(REPO), "cat-file", "-e", f"{CUT}:{pth}"], capture_output=True)
        if rr.returncode == 0:
            ok += 1
        else:
            bad.append(pth)
    out["astra_paper_relative_links"] = {"ok": ok, "broken": bad, "total": len(rel)}


@section
def snippets(out):
    """Appendix T python snippet, run verbatim; plus the k=3 period-65 witness through step 64."""
    A = {0, 1, 3, 7, 8, 10, 18, 32, 37, 38, 41, 43}
    hits = [sum(a in A and (a + d) % 52 in A and (a + 2 * d) % 52 in A for a in range(52)) for d in range(1, 53)]
    out["appT_assert_holds"] = hits == [0] * 51 + [12]
    W = [0, 3, 11, 12, 16, 23, 27, 28, 36, 39, 41, 47, 57, 63]
    S = set(W)
    h65 = [sum((a in S) and ((a + d) % 65 in S) and ((a + 2 * d) % 65 in S) for a in range(65)) for d in range(1, 66)]
    out["period65_zero_through_64_and_14_at_65"] = h65 == [0] * 64 + [14]
    out["cyclic_checks_52_65"] = [52 * 51, 65 * 64]
    # Section 8.1 'Maker-Breaker' and App.R counts handled elsewhere; here the arithmetic of the SAT receipts
    out["sat_receipts_arithmetic"] = {"326": 77 + 67 + 102 + 80, "312": (77 - 3 + 1) + (67 - 4 + 1) + (102 - 5 + 1) + (80 - 6 + 1),
                                      "fourteen": 2 + 3 + 4 + 5, "counts_75_64_98_75_sum": 75 + 64 + 98 + 75,
                                      "pairs_2544": sum(2 * k for k in range(3, 51))}
    out["ok"] = all([out["appT_assert_holds"], out["period65_zero_through_64_and_14_at_65"],
                     out["sat_receipts_arithmetic"]["326"] == 326, out["sat_receipts_arithmetic"]["312"] == 312,
                     out["sat_receipts_arithmetic"]["fourteen"] == 14, out["sat_receipts_arithmetic"]["pairs_2544"] == 2544])


@section
def maker_breaker(out):
    """3-AP Maker-Breaker on [1,N]: Maker wins iff she owns some a,a+d,a+2d. Exact minimax, N <= 11."""
    from functools import lru_cache

    def thresholds(N):
        aps = [(1 << (a - 1)) | (1 << (a + d - 1)) | (1 << (a + 2 * d - 1)) for a in range(1, N + 1)
               for d in range(1, N) if a + 2 * d <= N]
        full = (1 << N) - 1

        @lru_cache(maxsize=None)
        def maker_wins(m, b, maker_turn):
            for ap in aps:
                if m & ap == ap:
                    return True
            free = full & ~(m | b)
            if not free:
                return False
            if maker_turn:
                x = free
                while x:
                    lb = x & -x
                    x ^= lb
                    if maker_wins(m | lb, b, False):
                        return True
                return False
            x = free
            while x:
                lb = x & -x
                x ^= lb
                if not maker_wins(m, b | lb, True):
                    return False
            return True
        return maker_wins(0, 0, True), maker_wins(0, 0, False)

    res = {}
    for N in range(3, 12):
        res[N] = thresholds(N)
    out["maker_first_second_win_by_N"] = {str(k): list(v) for k, v in res.items()}
    out["first_N_maker_wins_moving_first"] = min(N for N, v in res.items() if v[0])
    out["first_N_maker_wins_moving_second"] = min(N for N, v in res.items() if v[1])
    out["monotone_after_threshold"] = all(res[N][0] for N in res if N >= out["first_N_maker_wins_moving_first"]) and \
        all(res[N][1] for N in res if N >= out["first_N_maker_wins_moving_second"])
    out["claim_5_and_10"] = out["first_N_maker_wins_moving_first"] == 5 and out["first_N_maker_wins_moving_second"] == 10


@section
def appL_exponent(out):
    """Appendix L: E(L) = -(L/ln L)^(1/6) + L^(1/7), L = ln N. Where is E > 0?"""
    def E(L):
        return -(L / log(L)) ** (1 / 6) + L ** (1 / 7)
    pos = [N for N in range(3, 2000) if log(N) > 1.0 and E(log(N)) > 0]
    out["smallest_N_with_E_positive_N<2000"] = pos[0] if pos else None
    out["E_negative_for_N_below"] = [N for N in range(3, 60) if E(log(N)) <= 0][-3:]
    lo, hi = 1e8, 1e11
    for _ in range(300):
        mid = (lo + hi) / 2
        if E(mid) > 0:
            lo = mid
        else:
            hi = mid
    out["L_crossover_numerical_approximation"] = lo
    out["E_at_N_1e200"] = round(E(200 * log(10)), 3)
    out["E_at_N_exp_1e9"] = E(1e9) > 0
    out["claim_positive_for_26_lt_N_lt_exp(2.0995e9)"] = (pos[0] if pos else None, round(lo / 1e9, 4))


@section
def values_from_oeis(out):
    r3, r4, r5 = (read_b(OEIS / f) for f in ("b003002.txt", "b003003.txt", "b003004.txt"))
    out["r3_100_150_211"] = [r3[100], r3[150], r3[211]]
    out["r4_142"] = r4[142]
    out["r5_115"] = r5[115]
    out["r3_max_index"] = max(r3)
    out["claims_agents_r4_142_58_r5_115_67"] = (r4[142] == 58 and r5[115] == 67)
    out["claims_r3_100_27_r3_150_35_r3_211_43"] = (r3[100], r3[150], r3[211]) == (27, 35, 43)
    out["r4_max_index"], out["r5_max_index"] = max(r4), max(r5)


@section
def beta_arith(out):
    """Arithmetic of drops and bracket widths printed in the papers (exact Fractions)."""
    a = {}
    a["6/19-8/27"] = str(F(6, 19) - F(8, 27))
    a["ratio_10/513_to_2/3363"] = str((F(6, 19) - F(8, 27)) / (F(56, 177) - F(6, 19)))
    a["3/13-11/48"] = str(F(3, 13) - F(11, 48))
    a["11/48-14/65"] = str(F(11, 48) - F(14, 65))
    a["16/39-11/27"] = str(F(16, 39) - F(11, 27))
    a["7/16-11/27"] = str(F(7, 16) - F(11, 27))
    a["monotone_chain_k4"] = F(11, 27) <= F(16, 39) <= F(23, 55) <= F(7, 16)
    a["5/9..5/8..16/25"] = [str(F(5, 8) - F(5, 9)), F(5, 8) < F(16, 25)]
    a["1/62_factors"] = len(range(3, 65))
    a["1/4094_factors"] = len(range(3, 4097))
    a["sum_71"] = (51 - 17) + (26 - 8) + (24 - 5)
    out.update({k: (v if not isinstance(v, bool) else bool(v)) for k, v in a.items()})
    out["monotone_chain_k4"] = bool(a["monotone_chain_k4"])


def main():
    out_path = Path(sys.argv[3])
    LOG["script_sha256"] = sha(Path(__file__).read_bytes())
    LOG["inputs_sha256"] = {f: sha((OEIS / f).read_bytes()) for f in ("b003002.txt", "b003003.txt", "b003004.txt")}
    LOG["cut_commit"] = git_bytes("rev-parse", CUT).decode().strip()
    for name, fn in SECTIONS.items():
        t0 = time.time()
        o = {}
        fn(o)
        o["_seconds"] = round(time.time() - t0, 2)
        LOG["sections"][name] = o
        print(name, "done", o["_seconds"], "s", flush=True)
    out_path.write_text(json.dumps(LOG, indent=1, sort_keys=True), encoding="ascii")


if __name__ == "__main__":
    main()
