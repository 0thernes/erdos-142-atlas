"""
High-speed WSL Linux binary DRAT-trim certification of r_5(F_5^3) <= 71 across all 2,759 canonical pairs.
Uses unmodified /usr/bin/cadical (1.7.3) + compiled unmodified drat-trim (binary DRAT on /dev/shm),
resuming seamlessly from b53_drat_progress.jsonl and writing b53_drat_certification_receipt.json.
"""
import os, sys, time, json, hashlib, tempfile, subprocess
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor, as_completed

OUT_DIR = Path("/mnt/l/Erdos 142/04_Research_Campaigns/10_Dec14_Omni_Breakthroughs/04_ag35_concrete_geometry_lean_and_drat")
PAIRS_PATH = OUT_DIR / "canonical_pairs_2759.json"
LOG_PATH = OUT_DIR / "b53_drat_progress.jsonl"
RECEIPT_PATH = OUT_DIR / "b53_drat_certification_receipt.json"
DRAT_TRIM = "/root/e142_omni/drat-trim"
CADICAL = "/usr/bin/cadical"

# Build AG(3, 5) 775 lines deterministically (identical to Windows script!)
PTS3 = [(x, y, z) for z in range(5) for x in range(5) for y in range(5)]
P3IDX = {p: i for i, p in enumerate(PTS3)}
LINES3 = sorted({
    tuple(sorted(P3IDX[((x + t * dx) % 5, (y + t * dy) % 5, (z + t * dz) % 5)] for t in range(5)))
    for (x, y, z) in PTS3
    for dx in range(5) for dy in range(5) for dz in range(5)
    if (dx, dy, dz) != (0, 0, 0)
})
assert len(LINES3) == 775

def seqcounter_atmost(lits, k, top_id):
    """Exact Sinz (2005) sequential counter encoding of sum(lits) <= k."""
    n = len(lits)
    clauses = []
    if k >= n:
        return clauses, top_id
    if k == 0:
        return [[-x] for x in lits], top_id
    # s[i][j] for i in 0..n-2, j in 0..k-1
    s = [[top_id + 1 + i * k + j for j in range(k)] for i in range(n - 1)]
    new_top = top_id + (n - 1) * k
    # (1) -x_0 v s_{0,0}
    clauses.append([-lits[0], s[0][0]])
    # (2) -s_{0,j} for j >= 1
    for j in range(1, k):
        clauses.append([-s[0][j]])
    # (3) For i = 1..n-2:
    for i in range(1, n - 1):
        clauses.append([-lits[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-lits[i], -s[i - 1][k - 1]])
    # (4) Final literal: -x_{n-1} v -s_{n-2, k-1}
    clauses.append([-lits[n - 1], -s[n - 2][k - 1]])
    return clauses, new_top

def seqcounter_atleast(lits, k, top_id):
    """Exact Sinz encoding of sum(lits) >= k via sum(-lits) <= len(lits) - k."""
    return seqcounter_atmost([-x for x in lits], len(lits) - k, top_id)

def certify_one_pair(args):
    pair_idx, oi, b0, b1 = args
    t0 = time.time()
    clauses = []
    for ln in LINES3:
        hit = False
        rem = []
        for idx in ln:
            if idx < 25:
                if (b0 >> idx) & 1:
                    hit = True; break
            elif idx < 50:
                if (b1 >> (idx - 25)) & 1:
                    hit = True; break
            else:
                rem.append(idx - 49)
        if not hit:
            if not rem:
                return {
                    "pair_idx": pair_idx, "orbit": oi, "b0": b0, "b1": b1,
                    "sat": False, "trivial_empty_clause": True,
                    "verified": True, "drat_lines": 0, "sat_sec": 0.0, "trim_sec": 0.0,
                    "cnf_sha256": "", "drat_sha256": ""
                }
            clauses.append(rem)
    top = 75
    c2, top = seqcounter_atmost(list(range(1, 26)), 9, top); clauses.extend(c2)
    c3, top = seqcounter_atmost(list(range(26, 51)), 10, top); clauses.extend(c3)
    c34, top = seqcounter_atmost(list(range(26, 76)), 26, top); clauses.extend(c34)
    c4, top = seqcounter_atleast(list(range(51, 76)), 16, top); clauses.extend(c4)

    dimacs_lines = [f"p cnf {top} {len(clauses)}"]
    dimacs_lines.extend(" ".join(map(str, cl)) + " 0" for cl in clauses)
    cnf_bytes = ("\n".join(dimacs_lines) + "\n").encode("ascii")
    cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()

    base_tmp = "/dev/shm" if os.path.isdir("/dev/shm") else None
    with tempfile.TemporaryDirectory(dir=base_tmp) as td:
        cnf_p = os.path.join(td, "p.cnf")
        drat_p = os.path.join(td, "p.drat")
        with open(cnf_p, "wb") as f:
            f.write(cnf_bytes)
        p_sat = subprocess.run([CADICAL, "-q", "--binary=true", cnf_p, drat_p], capture_output=True)
        sat_sec = time.time() - t0
        if p_sat.returncode == 10:  # SAT!
            return {"pair_idx": pair_idx, "orbit": oi, "b0": b0, "b1": b1, "sat": True, "verified": False}
        if p_sat.returncode != 20:  # Expected UNSAT=20
            return {"pair_idx": pair_idx, "orbit": oi, "b0": b0, "b1": b1, "sat": False, "verified": False, "cadical_rc": p_sat.returncode}
        # Hash binary DRAT directly
        h_drat = hashlib.sha256()
        drat_bytes_len = 0
        drat_steps = 0
        with open(drat_p, "rb") as f:
            while True:
                chunk = f.read(1 << 20)
                if not chunk: break
                h_drat.update(chunk)
                drat_bytes_len += len(chunk)
                drat_steps += chunk.count(b"\x00")
        drat_sha = h_drat.hexdigest()
        t1 = time.time()
        p_trim = subprocess.run([DRAT_TRIM, cnf_p, drat_p], capture_output=True, text=True)
        trim_sec = time.time() - t1

    verified = (p_trim.returncode == 0) and ("s VERIFIED" in p_trim.stdout)
    return {
        "pair_idx": pair_idx, "orbit": oi, "b0": b0, "b1": b1,
        "sat": False, "verified": verified, "drat_trim_rc": p_trim.returncode,
        "num_vars": top, "num_clauses": len(clauses),
        "drat_lines": drat_steps, "drat_bytes": drat_bytes_len, "drat_format": "binary",
        "sat_sec": round(sat_sec, 4), "trim_sec": round(trim_sec, 4),
        "cnf_sha256": cnf_sha, "drat_sha256": drat_sha
    }

if __name__ == "__main__":
    t_start = time.time()
    meta = json.loads(PAIRS_PATH.read_text(encoding="utf-8"))
    pairs = meta["pairs"]
    orbit_meta = meta["orbit_meta"]
    assert len(pairs) == 2759

    done = {}
    if LOG_PATH.exists():
        for line in LOG_PATH.read_text(encoding="utf-8").splitlines():
            if line.strip():
                r = json.loads(line)
                if r.get("verified") is True:
                    done[r["pair_idx"]] = r
    print(f"Loaded {len(pairs)} pairs; resuming from {len(done)} verified pairs.", flush=True)

    todo = [(idx, oi, b0, b1) for idx, (oi, b0, b1) in enumerate(pairs) if idx not in done]
    workers = 10
    print(f"Certifying {len(todo)} remaining pairs across {workers} WSL workers (native cadical + binary drat-trim on /dev/shm)...", flush=True)

    failures = []
    with ProcessPoolExecutor(max_workers=workers) as ex, open(LOG_PATH, "a", encoding="utf-8") as logf:
        futs = {ex.submit(certify_one_pair, item): item[0] for item in todo}
        completed = len(done)
        start_done = len(done)
        for fut in as_completed(futs):
            rec = fut.result()
            completed += 1
            if rec.get("verified"):
                done[rec["pair_idx"]] = rec
                logf.write(json.dumps(rec) + "\n")
            if completed % 50 == 0 or completed == len(pairs):
                logf.flush()
                elapsed = time.time() - t_start
                rate = (completed - start_done) / max(elapsed, 0.001)
                rem_min = (len(pairs) - completed) / max(rate, 0.001) / 60.0
                print(f"[{completed:4d}/{len(pairs)}] verified={rec['verified']} drat_steps={rec.get('drat_lines',0)} sat={rec.get('sat_sec',0):.2f}s trim={rec.get('trim_sec',0):.2f}s elapsed={elapsed/60:.2f}m eta={rem_min:.2f}m", flush=True)
            if rec.get("sat") or not rec.get("verified"):
                failures.append(rec)
                print(f"CRITICAL FAILURE on pair {rec['pair_idx']}: {rec}", flush=True)

    assert len(failures) == 0, f"Had {len(failures)} failures!"
    all_recs = [done[i] for i in range(len(pairs))]
    total_drat_lines = sum(r["drat_lines"] for r in all_recs)
    h_master = hashlib.sha256()
    for r in all_recs:
        h_master.update(f"{r['pair_idx']}:{r['b0']}:{r['b1']}:{r['cnf_sha256']}:{r['drat_sha256']}\n".encode("ascii"))
    receipt = {
        "theorem": "r_5(F_5^3) <= 71 (no 53-point line-blocker exists in AG(3,5))",
        "completed_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_canonical_pairs": len(pairs),
        "verified_unsat_pairs": sum(1 for r in all_recs if r["verified"] and not r["sat"]),
        "sat_counterexamples": sum(1 for r in all_recs if r["sat"]),
        "total_drat_proof_steps": total_drat_lines,
        "total_sat_cpu_sec": round(sum(r["sat_sec"] for r in all_recs), 2),
        "total_trim_cpu_sec": round(sum(r["trim_sec"] for r in all_recs), 2),
        "wall_time_sec_this_run": round(time.time() - t_start, 2),
        "orbit_breakdown": orbit_meta,
        "master_merkle_sha256": h_master.hexdigest(),
        "specimens_dir": "drat_specimens (25 complete ASCII CNF+DRAT specimens archived for direct Windows/Linux drat-trim replay)",
        "verifiers": {
            "sat_solvers": ["CaDiCaL 1.9.5 (PySAT, pairs 0..530)", "CaDiCaL 1.7.3 (Linux native, remaining pairs)"],
            "drat_checker": "drat-trim (unmodified C reference verifier, 100% s VERIFIED)"
        },
        "pairs": all_recs
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"\n=== ALL {len(pairs)}/{len(pairs)} PAIRS 100% DRAT-TRIM VERIFIED ===", flush=True)
    print(f"Total DRAT proof steps: {total_drat_lines:,}", flush=True)
    print(f"Master SHA-256: {receipt['master_merkle_sha256']}", flush=True)
    print(f"Receipt written to: {RECEIPT_PATH}", flush=True)
