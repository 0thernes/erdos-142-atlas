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
A fresh pass checks every selected proof. Resuming accepts validated input
records as a checkpoint only. It cannot authenticate proofs no longer on disk.
"""
import argparse
import concurrent.futures
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


from audit_h5 import MODES, audit, require, sha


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
    require(len(S) == 1135, f"Expected 1135 canonical 9-blockers, got {len(S)}")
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
    require(a_reps == REPS6, f"A-reps mismatch: {a_reps} != {REPS6}")
    require(len(pairs) == 2759, f"Expected 2759 canonical pairs, got {len(pairs)}")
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
    with tempfile.TemporaryDirectory() as td:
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
        require(p1.returncode == 20, f"PHP(3,2) cadical failed rc={p1.returncode}")
        p2 = subprocess.run([checker_bin, cnf_p, lrat_p], capture_output=True, text=True)
        require(p2.returncode == 0, f"PHP(3,2) check failed: {p2.stderr}")
        # Control 1: truncated proof
        with open(lrat_p) as f:
            lines = f.readlines()
        trunc_p = os.path.join(td, "trunc.lrat")
        with open(trunc_p, "w") as f:
            # Remove the empty clause itself, even if deletions follow it.
            end = next(i for i, line in enumerate(lines) if line.split()[1:2] == ["0"])
            f.writelines(lines[:end])
        pt1 = subprocess.run([checker_bin, cnf_p, trunc_p], capture_output=True, text=True)
        require(pt1.returncode == 1, "Truncated LRAT unexpectedly accepted!")
        # Control 2: bogus unit clause
        bogus_p = os.path.join(td, "bogus.lrat")
        with open(bogus_p, "w") as f:
            f.write("10 1 0 1 0\n11 0 10 0\n")
        pt2 = subprocess.run([checker_bin, cnf_p, bogus_p], capture_output=True, text=True)
        require(pt2.returncode == 1, "Bogus LRAT unexpectedly accepted!")
        # Control 3: SAT instance must not produce UNSAT
        sat_p = os.path.join(td, "sat.cnf")
        with open(sat_p, "w") as f:
            f.write("p cnf 2 1\n1 2 0\n")
        ps = subprocess.run(["cadical", "--lrat=true", "--binary=false", "-q", sat_p, os.path.join(td, "sat.lrat")])
        require(ps.returncode == 10, f"SAT control expected rc=10, got {ps.returncode}")
    print("CONTROLS: PASS (php32_ok=0 trunc_reject=1 bogus_reject=1 sat_rc=10)", flush=True)


def solve_one(args):
    idx, am, bm, mode, checker_bin, expected_sha = args
    nv, clauses = encode_cnf(am, bm, mode)
    lines = [f"p cnf {nv} {len(clauses)}\n"]
    lines.extend(" ".join(map(str, c)) + " 0\n" for c in clauses)
    cnf_bytes = "".join(lines).encode("ascii")
    cnf_sha = sha(cnf_bytes)
    require(cnf_sha == expected_sha, ("independent CNF mismatch", mode, idx))
    with tempfile.TemporaryDirectory() as td:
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
        lrat_sha = sha(lrat_data)
        lrat_sz = len(lrat_data)
        if p2.returncode != 0:
            return (idx, mode, False, f"lrat_check fail: {p2.stderr.strip()}", cnf_sha, lrat_sha, lrat_sz, 0, 0, 0, 0, t1 - t0, t2 - t1)
        m = re.fullmatch(r"LRAT_VERIFIED_UNSAT orig=(\d+) rup=(\d+) rat=(\d+) del=(\d+)", p2.stdout.strip())
        require(m and lrat_sz, "missing checker summary or proof")
        orig, rup, rat, dlt = (int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)))
        require(orig == len(clauses) and rup > 0, "inconsistent checker counts")
        return (idx, mode, True, "OK", cnf_sha, lrat_sha, lrat_sz, orig, rup, rat, dlt, t1 - t0, t2 - t1)


FIELDS = ("mode", "pair_idx", "status", "cnf_sha256", "lrat_sha256", "lrat_bytes",
          "orig", "rup", "rat", "del", "solve_s", "check_s")
ROOT = Path(__file__).resolve().parent


def read_records(path, header, expected):
    """Validate each record against its exact mode, ordered pair and DIMACS bytes."""
    rows = {}
    with path.open(encoding="ascii") as f:
        require(f.readline() == header, "incompatible checkpoint provenance or scope")
        require(f.readline() == "\t".join(FIELDS) + "\n", "invalid checkpoint schema")
        for line in f:
            fields = line.rstrip("\n").split("\t")
            require(line.endswith("\n") and len(fields) == len(FIELDS), "partial checkpoint row")
            mode, index, status, cnf, proof = fields[:5]
            key = mode, int(index)
            require(index == str(key[1]) and key in expected, ("unknown instance", key))
            require(key not in rows, ("duplicate instance", key))
            require(status == "OK" and cnf == expected[key], ("status or CNF mismatch", key))
            require(re.fullmatch("[0-9a-f]{64}", proof), ("invalid proof digest", key))
            size, orig, rup, rat, deleted = map(int, fields[5:10])
            require(size > 0 and orig == 2707 and rup > 0 and min(rat, deleted) >= 0,
                    ("invalid proof accounting", key))
            times = list(map(float, fields[10:]))
            require(all(math.isfinite(t) and t >= 0 for t in times), ("invalid timing", key))
            rows[key] = line
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", help="compiled lrat_check executable")
    parser.add_argument("table", type=Path, help="write a fresh TSV or continue a matching v2 table")
    parser.add_argument("workers", nargs="?", type=int, default=1)
    parser.add_argument("--sample", action="store_true", help="only pair 0 in each placement")
    args = parser.parse_args()
    require(args.workers > 0, "workers must be positive")
    checker = Path(args.checker).resolve(strict=True)
    solver = shutil.which("cadical")
    require(solver, "cadical must be on PATH")
    digests = {}
    report = audit(ROOT, cnf_digests=digests)
    recorded = json.loads((ROOT / "encoding-checks.json").read_text(encoding="utf-8"))
    for name in ("pairs_sha256", "cnf_index_sha256", "cnf_prefix_matches"):
        require(report[name] == recorded[name], ("input audit drift", name))
    pairs = build_canonical_pairs_2759()
    pairs_sha = sha("".join(f"{a} {b}\n" for a, b in pairs).encode("ascii"))
    require(pairs_sha == report["pairs_sha256"], "ordered pair digest")
    scope = "sample" if args.sample else "full"
    expected = {(mode, i): digests[mode, i] for mode in MODES
                for i in range(1 if args.sample else len(pairs))}
    header = (f"# h5-v2 scope={scope} pairs={pairs_sha} inputs={report['cnf_index_sha256']} "
              f"checker={sha(checker.read_bytes())} solver={sha(Path(solver).read_bytes())} "
              f"driver={sha(Path(__file__).read_bytes())}\n")
    path = args.table
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists():
        with path.open("x", encoding="ascii", newline="\n") as out:
            out.write(header + "\t".join(FIELDS) + "\n")
    previous = read_records(path, header, expected)
    run_controls(str(checker))
    fresh = {}
    todo = [(i, *pairs[i], mode, str(checker), digest)
            for (mode, i), digest in expected.items() if (mode, i) not in previous]
    if todo:
        with path.open("a", encoding="ascii", newline="\n") as out, \
                concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as pool:
            for res in pool.map(solve_one, todo, chunksize=4):
                i, mode, ok, msg, cnf, proof, size, orig, rup, rat, deleted, ts, tc = res
                key = mode, i
                require(ok, (key, msg))
                require(key not in previous and key not in fresh and expected[key] == cnf,
                        ("unexpected result", key))
                line = (f"{mode}\t{i}\tOK\t{cnf}\t{proof}\t{size}\t{orig}\t{rup}\t{rat}\t"
                        f"{deleted}\t{ts:.4f}\t{tc:.4f}\n")
                fresh[key] = line
                out.write(line)
                out.flush()
                if len(fresh) % 500 == 0:
                    print(f"Fresh proofs checked: {len(fresh)}/{len(todo)}", flush=True)
    final = read_records(path, header, expected)
    require(final == previous | fresh and final.keys() == expected.keys(),
            "changed checkpoint or incomplete placement coverage")
    print(f"scope={scope} records={len(final)} fresh_proofs={len(fresh)} "
          f"prior_records_without_replay={len(previous)}")
    if previous:
        print("Checkpoint records were reused. A complete fresh replay needs a new output path.")
    elif args.sample:
        print("Five sample proofs checked. This does not certify the full search.")
    else:
        require(len(fresh) == 13795, "full proof count")
        print("ALL_13795_AG35_LRAT_VERIFIED_UNSAT")


if __name__ == "__main__":
    main()
