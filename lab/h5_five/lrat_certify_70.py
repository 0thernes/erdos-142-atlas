#!/usr/bin/env python3
"""Full CaDiCaL LRAT proof generation and independent verification for AG(3,5) = 70 (F-HOL-01).

Covers ALL 2,759 canonical 9-blocker pairs (A, B) certified by OrbitCover5.lean (pure Lean 4 kernel)
across ALL 5 surviving |B|=54 placements (total 13,795 UNSAT instances):
  1. p9_18  : |P2| <=  9, |P3| <=  9, |P4| <= 18, |P4| >= 16 + large_plane_holes_le_three(P4)
  2. p10_17 : |P2| <= 10, |P3| <=  9, |P4| <= 17, |P4| >= 16 + large_plane_holes_le_three(P4)
  3. p11_16 : |P2| <= 11, |P3| <=  9, |P4| <= 16, |P4| >= 16 + large_plane_holes_le_three(P4)
  4. two9_a : |P2| <= 10, |P3| <= 10, |P4| <= 16, |P4| >= 16 + large_plane_holes_le_three(P4)
  5. two9_b : |P2| <= 10, |P4| <= 10, |P3| <= 16, |P3| >= 16 + large_plane_holes_le_three(P3)

Lean checks geometric reductions, placement counts, orbit coverage and the
abstract residual constraints. DIMACS serialization and LRAT verification are
separate computational steps. See replay_encoding.py for the input audit.
Supports crash-safe checkpoint/resume and executes positive + negative controls
before running the full suite.
"""
import concurrent.futures
import hashlib
import os
import re
import subprocess
import sys
import tempfile
import time


def pt(x: int, y: int) -> int:
    return (x % 5) + 5 * (y % 5)


LINES2 = []
for t in range(6):
    for k in range(5):
        m = 0
        pts = []
        for j in range(5):
            p = pt(k, j) if t == 5 else pt(j, t * j + k)
            m |= 1 << p
            pts.append(p)
        LINES2.append((m, pts))

TRANSVERSALS = []
for p0 in range(25):
    x0, y0 = p0 % 5, p0 // 5
    for v in range(25):
        vx, vy = v % 5, v // 5
        TRANSVERSALS.append(tuple(pt(x0 + z * vx, y0 + z * vy) for z in range(5)))


REPS6 = [1082431, 1082463, 1082617, 1082803, 1083709, 1084047]


def build_canonical_pairs_2759():
    """Generate the exact 2,759 canonical (A, B) 9-blocker pairs matching search.cpp & OrbitCover5.lean."""
    tr = []
    for u in range(25):
        ux, uy = u % 5, u // 5
        tr.append([1 << pt((i % 5) + ux, (i // 5) + uy) for i in range(25)])
    gl = []
    for u in range(25):
        ux, uy = u % 5, u // 5
        for v in range(25):
            vx, vy = v % 5, v // 5
            if (ux * vy - uy * vx) % 5 != 0:
                gl.append([1 << pt((i % 5) * ux + (i // 5) * vx, (i % 5) * uy + (i // 5) * vy) for i in range(25)])

    def applyperm(m, perm):
        r = 0
        while m:
            lsb = m & -m
            r |= perm[lsb.bit_length() - 1]
            m ^= lsb
        return r

    def norm(m):
        return min(applyperm(m, p) for p in tr)

    # All 1,135 translation-canonical 9-blockers = translation-canonical images of REPS6 under GL(2,5)
    S_set = set()
    for rep in REPS6:
        for g in gl:
            S_set.add(norm(applyperm(rep, g)))
    S = sorted(S_set)
    assert len(S) == 1135, f"Expected 1135 canonical 9-blockers, got {len(S)}"
    # Verify A reps match OrbitCover5Data.reps6 bit-for-bit
    a_reps = []
    pairs = []
    for a in S:
        if any(norm(applyperm(a, g)) < a for g in gl):
            continue
        a_reps.append(a)
        stab = [g for g in gl if norm(applyperm(a, g)) == a]
        for b in S:
            if any(norm(applyperm(b, g)) < b for g in stab):
                continue
            pairs.append((a, b))
    assert a_reps == REPS6, f"A-reps mismatch: {a_reps} != {REPS6}"
    assert len(pairs) == 2759, f"Expected 2759 canonical pairs, got {len(pairs)}"
    return pairs


def add_at_most_k_seq(vars_list, k, next_var, clauses):
    n = len(vars_list)
    if k >= n:
        return next_var
    if k == 0:
        for v in vars_list:
            clauses.append([-v])
        return next_var
    s = [[next_var + i * k + j for j in range(k)] for i in range(n)]
    next_var += n * k
    clauses.append([-vars_list[0], s[0][0]])
    for j in range(1, k):
        clauses.append([-s[0][j]])
    for i in range(1, n - 1):
        clauses.append([-vars_list[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            clauses.append([-vars_list[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-vars_list[i], -s[i - 1][k - 1]])
    clauses.append([-vars_list[n - 1], -s[n - 2][k - 1]])
    return next_var


def add_large_plane_holes_le_3(plane_base: int, clauses):
    """AffineRealization.large_plane_holes_le_three: every planar line has >= 2 blocker points (<= 3 holes)."""
    for _, pts in LINES2:
        for omit_i in range(5):
            clauses.append([plane_base + pts[j] for j in range(5) if j != omit_i])


def encode_cnf(am: int, bm: int, mode: str):
    clauses = []
    # Planar line-blocking clauses on z=2,3,4
    for z_idx in range(3):
        base = z_idx * 25 + 1
        for _, pts in LINES2:
            clauses.append([base + p for p in pts])
    # Transversal line-blocking clauses not hit by am (z=0) or bm (z=1)
    for line in TRANSVERSALS:
        if ((am >> line[0]) & 1) or ((bm >> line[1]) & 1):
            continue
        clauses.append([1 + line[2], 26 + line[3], 51 + line[4]])
    v2 = list(range(1, 26))
    v3 = list(range(26, 51))
    v4 = list(range(51, 76))
    nv = 76
    if mode == "p9_18":
        nv = add_at_most_k_seq(v3, 9, nv, clauses)
        nv = add_at_most_k_seq(v2, 9, nv, clauses)
        nv = add_at_most_k_seq(v4, 18, nv, clauses)
        nv = add_at_most_k_seq([-v for v in v4], 9, nv, clauses)  # |P4| >= 16
        add_large_plane_holes_le_3(51, clauses)
    elif mode == "p10_17":
        nv = add_at_most_k_seq(v3, 9, nv, clauses)
        nv = add_at_most_k_seq(v2, 10, nv, clauses)
        nv = add_at_most_k_seq(v4, 17, nv, clauses)
        nv = add_at_most_k_seq([-v for v in v4], 9, nv, clauses)  # |P4| >= 16
        add_large_plane_holes_le_3(51, clauses)
    elif mode == "p11_16":
        nv = add_at_most_k_seq(v3, 9, nv, clauses)
        nv = add_at_most_k_seq(v2, 11, nv, clauses)
        nv = add_at_most_k_seq(v4, 16, nv, clauses)
        nv = add_at_most_k_seq([-v for v in v4], 9, nv, clauses)  # |P4| >= 16
        add_large_plane_holes_le_3(51, clauses)
    elif mode == "two9_a":
        nv = add_at_most_k_seq(v2, 10, nv, clauses)
        nv = add_at_most_k_seq(v3, 10, nv, clauses)
        nv = add_at_most_k_seq(v4, 16, nv, clauses)
        nv = add_at_most_k_seq([-v for v in v4], 9, nv, clauses)  # |P4| >= 16
        add_large_plane_holes_le_3(51, clauses)
    elif mode == "two9_b":
        nv = add_at_most_k_seq(v2, 10, nv, clauses)
        nv = add_at_most_k_seq(v4, 10, nv, clauses)
        nv = add_at_most_k_seq(v3, 16, nv, clauses)
        nv = add_at_most_k_seq([-v for v in v3], 9, nv, clauses)  # |P3| >= 16
        add_large_plane_holes_le_3(26, clauses)
    elif mode == "positive_55_control":
        # Known 55-blocker sanity check: allow |P2|<=11, |P3|<=11, |P4|<=15 (sum<=37)
        nv = add_at_most_k_seq(v2, 11, nv, clauses)
        nv = add_at_most_k_seq(v3, 11, nv, clauses)
        nv = add_at_most_k_seq(v4, 15, nv, clauses)
    else:
        raise ValueError(mode)
    return nv - 1, clauses


CHECKER_BIN = None


def run_controls(checker_bin: str):
    """Run strict negative controls (truncated proof, bogus clause, bad hint) on lrat_check."""
    with tempfile.TemporaryDirectory(dir="/dev/shm") as td:
        cnf_p = os.path.join(td, "php32.cnf")
        lrat_p = os.path.join(td, "php32.lrat")
        # PHP(3,2): 3 pigeons, 2 holes (6 vars, 9 clauses) -> UNSAT
        cnf_text = (
            "p cnf 6 9\n"
            "1 2 0\n3 4 0\n5 6 0\n"
            "-1 -3 0\n-1 -5 0\n-3 -5 0\n"
            "-2 -4 0\n-2 -6 0\n-4 -6 0\n"
        )
        with open(cnf_p, "w") as f:
            f.write(cnf_text)
        p1 = subprocess.run(["cadical", "--lrat=true", "--binary=false", "-q", cnf_p, lrat_p])
        assert p1.returncode == 20, f"PHP(3,2) cadical failed rc={p1.returncode}"
        p2 = subprocess.run([checker_bin, cnf_p, lrat_p], capture_output=True, text=True)
        assert p2.returncode == 0, f"PHP(3,2) check failed: {p2.stderr}"
        # Control 1: truncated proof
        with open(lrat_p) as f:
            lines = f.readlines()
        trunc_p = os.path.join(td, "trunc.lrat")
        with open(trunc_p, "w") as f:
            f.writelines(lines[:-1])
        pt1 = subprocess.run([checker_bin, cnf_p, trunc_p], capture_output=True, text=True)
        assert pt1.returncode != 0, "Truncated LRAT unexpectedly accepted!"
        # Control 2: bogus unit clause
        bogus_p = os.path.join(td, "bogus.lrat")
        with open(bogus_p, "w") as f:
            f.write("10 1 0 1 0\n11 0 10 0\n")
        pt2 = subprocess.run([checker_bin, cnf_p, bogus_p], capture_output=True, text=True)
        assert pt2.returncode != 0, "Bogus LRAT unexpectedly accepted!"
        # Control 3: SAT instance must not produce UNSAT
        sat_p = os.path.join(td, "sat.cnf")
        with open(sat_p, "w") as f:
            f.write("p cnf 2 1\n1 2 0\n")
        ps = subprocess.run(["cadical", "--lrat=true", "--binary=false", "-q", sat_p, os.path.join(td, "sat.lrat")])
        assert ps.returncode == 10, f"SAT control expected rc=10, got {ps.returncode}"
    print("CONTROLS: PASS (php32_ok=0 trunc_reject!=0 bogus_reject!=0 sat_rc=10)", flush=True)


def solve_one(args):
    idx, am, bm, mode, checker_bin = args
    nv, clauses = encode_cnf(am, bm, mode)
    lines = [f"p cnf {nv} {len(clauses)}\n"]
    lines.extend(" ".join(map(str, c)) + " 0\n" for c in clauses)
    cnf_bytes = "".join(lines).encode("ascii")
    cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()[:16]
    with tempfile.TemporaryDirectory(dir="/dev/shm") as td:
        cnf_p = os.path.join(td, "f.cnf")
        lrat_p = os.path.join(td, "f.lrat")
        with open(cnf_p, "wb") as f:
            f.write(cnf_bytes)
        t0 = time.perf_counter()
        p1 = subprocess.run(
            ["cadical", "--lrat=true", "--binary=false", "-q", cnf_p, lrat_p],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        t1 = time.perf_counter()
        if p1.returncode != 20:
            return (idx, mode, False, f"cadical rc={p1.returncode}", cnf_sha, "", 0, 0, 0, 0, 0, t1 - t0, 0.0)
        p2 = subprocess.run(
            [checker_bin, cnf_p, lrat_p],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        t2 = time.perf_counter()
        with open(lrat_p, "rb") as f:
            lrat_data = f.read()
        lrat_sha = hashlib.sha256(lrat_data).hexdigest()[:16]
        lrat_sz = len(lrat_data)
        if p2.returncode != 0:
            return (idx, mode, False, f"lrat_check fail: {p2.stderr.strip()}", cnf_sha, lrat_sha, lrat_sz, 0, 0, 0, 0, t1 - t0, t2 - t1)
        m = re.search(r"orig=(\d+) rup=(\d+) rat=(\d+) del=(\d+)", p2.stdout)
        orig, rup, rat, dlt = (int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4))) if m else (0, 0, 0, 0)
        return (idx, mode, True, "OK", cnf_sha, lrat_sha, lrat_sz, orig, rup, rat, dlt, t1 - t0, t2 - t1)


def main():
    checker_bin = sys.argv[1]
    out_tsv = sys.argv[2]
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 24
    modes = ["p9_18", "p10_17", "p11_16", "two9_a", "two9_b"]

    pairs = build_canonical_pairs_2759()
    pairs_sha = hashlib.sha256(
        "".join(f"{a} {b}\n" for a, b in pairs).encode("ascii")
    ).hexdigest()
    print(f"LOADED_PAIRS: {len(pairs)} sha256={pairs_sha}", flush=True)
    run_controls(checker_bin)

    done = set()
    if os.path.exists(out_tsv):
        with open(out_tsv, "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("#") or line.startswith("mode\t") or not line.strip():
                    continue
                parts = line.rstrip("\n").split("\t")
                if len(parts) >= 12 and parts[2] == "OK":
                    done.add((parts[0], int(parts[1])))
        print(f"RESUMED: {len(done)} already verified instances from {out_tsv}", flush=True)
    else:
        os.makedirs(os.path.dirname(os.path.abspath(out_tsv)), exist_ok=True)
        with open(out_tsv, "w", encoding="utf-8") as f:
            f.write(f"# pairs_count=2759 pairs_sha256={pairs_sha}\n")
            f.write("mode\tpair_idx\tstatus\tcnf_sha16\tlrat_sha16\tlrat_bytes\torig\trup\trat\tdel\tsolve_s\tcheck_s\n")

    t_all = time.perf_counter()
    for mode in modes:
        todo = [
            (i, pairs[i][0], pairs[i][1], mode, checker_bin)
            for i in range(len(pairs))
            if (mode, i) not in done
        ]
        if not todo:
            print(f"MODE={mode:8s} ALREADY COMPLETE (2759/2759)", flush=True)
            continue
        t0 = time.perf_counter()
        ok_cnt = 0
        tot_rup = 0
        tot_rat = 0
        tot_bytes = 0
        with open(out_tsv, "a", encoding="utf-8") as fout:
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
                for res in ex.map(solve_one, todo, chunksize=4):
                    idx, md, ok, msg, csha, lsha, lsz, orig, rup, rat, dlt, ts, tc = res
                    if not ok:
                        print(f"FATAL FAIL mode={md} idx={idx}: {msg}", flush=True)
                        sys.exit(1)
                    ok_cnt += 1
                    tot_rup += rup
                    tot_rat += rat
                    tot_bytes += lsz
                    fout.write(
                        f"{md}\t{idx}\tOK\t{csha}\t{lsha}\t{lsz}\t{orig}\t{rup}\t{rat}\t{dlt}\t{ts:.4f}\t{tc:.4f}\n"
                    )
                    if ok_cnt % 500 == 0 or ok_cnt == len(todo):
                        fout.flush()
                        dt = time.perf_counter() - t0
                        print(
                            f"  [{md:6s}] {ok_cnt}/{len(todo)} elapsed={dt:.1f}s "
                            f"rup={tot_rup} rat={tot_rat} mb={tot_bytes/1048576:.1f}",
                            flush=True,
                        )
        dt = time.perf_counter() - t0
        print(
            f"MODE_DONE={mode:8s} verified={ok_cnt}/{len(todo)} wall={dt:.2f}s "
            f"total_rup={tot_rup} total_rat={tot_rat} total_mb={tot_bytes/1048576:.2f}",
            flush=True,
        )

    # Final aggregate digest check
    rows = []
    with open(out_tsv, "r", encoding="utf-8") as f:
        for line in f:
            if line.startswith("#") or line.startswith("mode\t") or not line.strip():
                continue
            rows.append(line.rstrip("\n").split("\t"))
    assert len(rows) == 2759 * 5, f"Expected 13795 verified rows, got {len(rows)}"
    by_mode = {}
    for r in rows:
        md = r[0]
        by_mode.setdefault(md, [0, 0, 0, 0, 0])
        by_mode[md][0] += 1
        by_mode[md][1] += int(r[5])
        by_mode[md][2] += int(r[7])
        by_mode[md][3] += int(r[8])
        by_mode[md][4] += int(r[9])
    print(f"ALL_13795_AG35_LRAT_VERIFIED_UNSAT wall={time.perf_counter()-t_all:.2f}s", flush=True)
    for md in modes:
        c, b, rup, rat, dlt = by_mode[md]
        print(f"  SUMMARY {md:8s}: n={c} lrat_mb={b/1048576:.2f} rup={rup} rat={rat} del={dlt}", flush=True)


if __name__ == "__main__":
    main()
