#!/usr/bin/env python3
"""Hybrid cube-and-conquer for r3_212_44_sb + 128 march_cu cubes (tautological cover).
Phase A: up to WORKERS kissat --unsat -n (no proof) until the wall deadline.
Phase B: any cube that finishes UNSAT is re-solved with binary DRAT, one at a time,
verified with drat-trim, hashed, and the proof is deleted. SAT: extract/check a 44-set
and stop further solves. Disk-safe: proofs are serialized and aborted if free < 25G.
"""
import hashlib, json, os, shutil, subprocess, sys, time, threading, queue
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from pathlib import Path
from zoneinfo import ZoneInfo

PT = ZoneInfo("America/Los_Angeles")
ROOT = Path("/workspace/erdos142/notes/t30u-sat")
CNC = ROOT / "cnc"
WORK = CNC / "work"
BASE = ROOT / "r3_212_44_sb.cnf"
CUBES = ROOT / "march_cubes.icnf"
KISSAT = "/workspace/tools/kissat/build/kissat"
DRAT = "/workspace/tools/drat-trim/drat-trim"
DEADLINE = time.time() + float(sys.argv[1]) if len(sys.argv) > 1 else time.time() + 3 * 3600
WORKERS = min((os.cpu_count() or 8) - 1, 7)
MIN_FREE_G = 25.0
REC = CNC / "kissat_receipts.jsonl"
LOG = CNC / "kissat_run.log"
lock = threading.Lock()
stop = threading.Event()
proof_q = queue.Queue()

def pt():
    return datetime.now(PT).strftime("%Y-%m-%d %H:%M:%S %Z")

def log(m):
    with lock:
        line = f"[{pt()}] {m}"
        print(line, flush=True)
        LOG.open("a").write(line + "\n")

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()

def free_g():
    return shutil.disk_usage(ROOT).free / 2**30

cubes = [[int(x) for x in l.split()[1:] if x != "0"]
         for l in CUBES.read_text().splitlines() if l.startswith("a ")]
hdr = None
body = []
for l in BASE.open():
    if l.startswith("p cnf"):
        hdr = l
    elif not l.startswith("c"):
        body.append(l)
nv, nc = map(int, hdr.split()[2:4])

def write_cnf(i, lits):
    p = WORK / f"cube_{i:03d}.cnf"
    with p.open("w") as f:
        f.write(f"p cnf {nv} {nc + len(lits)}\n")
        f.writelines(f"{x} 0\n" for x in lits)
        f.writelines(body)
    return p

def checkmodel(out):
    occ = sorted(int(t) for l in out.splitlines() if l.startswith("v ")
                 for t in l.split()[1:] if 0 < int(t) <= 212)
    s = set(occ)
    ap = [(a, b, 2 * b - a) for a in occ for b in occ if a < b and 2 * b - a in s]
    return {"size": len(occ), "sites": occ, "ap3": ap[:5], "ok": len(occ) >= 44 and not ap}

def emit(rec):
    with lock:
        REC.open("a").write(json.dumps(rec, sort_keys=True) + "\n")

def kissat(cnf, limit, proof=None):
    cmd = [KISSAT, "--unsat", f"--time={max(1, int(limit))}", str(cnf)]
    cmd.append(str(proof) if proof else "-n")
    t0 = time.monotonic()
    r = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.monotonic() - t0
    st = "UNSAT" if r.returncode == 20 else "SAT" if r.returncode == 10 else "UNKNOWN"
    return st, dt, r.stdout, r.returncode

def solve_noproof(i):
    rec = {"cube": i, "lits": cubes[i], "phase": "A"}
    left = DEADLINE - time.time()
    if left < 90 or stop.is_set():
        rec.update(status="SKIPPED", end_pt=pt(), left_s=round(left, 1))
        emit(rec)
        log(f"A cube {i:03d} SKIPPED left={left:.0f}s")
        return rec
    cnf = write_cnf(i, cubes[i])
    st, dt, out, rc = kissat(cnf, left)
    rec.update(status=st, secs=round(dt, 1), kissat_rc=rc, end_pt=pt())
    if st == "SAT":
        rec["model"] = checkmodel(out)
        (CNC / f"SAT_cube_{i:03d}.out").write_text(out)
        log(f"A cube {i:03d} SAT {dt:.1f}s model_ok={rec['model']['ok']} size={rec['model']['size']}")
        stop.set()
    elif st == "UNSAT":
        rec["cnf_sha256"] = sha(cnf)
        log(f"A cube {i:03d} UNSAT {dt:.1f}s — queued for proof")
        proof_q.put((i, rec["cnf_sha256"], rec["secs"]))
    else:
        log(f"A cube {i:03d} {st} {dt:.1f}s")
    cnf.unlink(missing_ok=True)
    emit(rec)
    return rec

def proof_worker():
    results = []
    while True:
        item = proof_q.get()
        if item is None:
            proof_q.task_done()
            break
        i, cnf_sha, p1s = item
        rec = {"cube": i, "phase": "B", "cnf_sha256": cnf_sha, "p1_s": p1s}
        left = DEADLINE - time.time()
        # Need enough time: re-solve should be comparable to the no-proof time, plus trim.
        if left < 90 or free_g() < MIN_FREE_G:
            rec.update(status="SKIPPED", end_pt=pt(), left_s=round(left, 1), free_g=round(free_g(), 2))
            emit(rec)
            log(f"B cube {i:03d} SKIPPED left={left:.0f}s free={free_g():.1f}G")
            results.append(rec)
            proof_q.task_done()
            continue
        cnf = write_cnf(i, cubes[i])
        proof = WORK / f"cube_{i:03d}.drat"
        # Budget: remaining wall, but leave a little for trim / later cubes.
        limit = left - 30
        st, dt, out, rc = kissat(cnf, limit, proof)
        rec.update(status=st, secs=round(dt, 1), kissat_rc=rc, end_pt=pt(), free_g=round(free_g(), 2))
        if st == "SAT":
            rec["model"] = checkmodel(out)
            (CNC / f"SAT_cube_{i:03d}.out").write_text(out)
            log(f"B cube {i:03d} SAT during reproof {dt:.1f}s (unexpected vs A)")
            stop.set()
        elif st == "UNSAT" and proof.is_file():
            rec["drat_bytes"] = proof.stat().st_size
            rec["drat_sha256"] = sha(proof)
            t1 = time.monotonic()
            trim_t = max(60, int(DEADLINE - time.time()))
            tr = subprocess.run([DRAT, str(cnf), str(proof), "-t", str(trim_t)],
                                capture_output=True, text=True)
            rec["drat_trim_s"] = round(time.monotonic() - t1, 1)
            tout = (tr.stdout or "") + (tr.stderr or "")
            if "s VERIFIED" in tout:
                rec["drat_trim"] = "VERIFIED"
            elif "NOT VERIFIED" in tout:
                rec["drat_trim"] = "NOT VERIFIED"
            else:
                rec["drat_trim"] = "TIMEOUT/UNKNOWN"
            log(f"B cube {i:03d} UNSAT {dt:.1f}s drat={rec['drat_bytes']} trim={rec['drat_trim']} {rec['drat_trim_s']}s free={free_g():.1f}G")
        else:
            rec["drat_bytes"] = proof.stat().st_size if proof.is_file() else 0
            log(f"B cube {i:03d} {st} {dt:.1f}s drat={rec.get('drat_bytes', 0)} free={free_g():.1f}G")
        proof.unlink(missing_ok=True)
        cnf.unlink(missing_ok=True)
        emit(rec)
        results.append(rec)
        proof_q.task_done()
    return results

def main():
    WORK.mkdir(parents=True, exist_ok=True)
    log(f"HYBRID start: {len(cubes)} cubes, {WORKERS} no-proof workers + 1 serial proof worker, "
        f"deadline {datetime.fromtimestamp(DEADLINE, PT):%H:%M:%S %Z}, free {free_g():.1f}G")
    proof_thread = threading.Thread(target=proof_worker, name="proofB", daemon=False)
    proof_thread.start()
    results_a = []
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        futs = {ex.submit(solve_noproof, i): i for i in range(len(cubes))}
        for fut in as_completed(futs):
            try:
                results_a.append(fut.result())
            except Exception as e:
                i = futs[fut]
                rec = {"cube": i, "phase": "A", "status": "ERROR", "error": str(e), "end_pt": pt()}
                emit(rec)
                log(f"A cube {i:03d} ERROR {e}")
                results_a.append(rec)
    # Wait for any queued proofs (or skip if no time)
    proof_q.put(None)
    proof_thread.join(timeout=max(1, DEADLINE - time.time() + 5))
    by = {}
    for r in results_a:
        by.setdefault(r.get("status", "?"), []).append(r.get("cube"))
    # Phase B receipts were appended separately; read the file for B verified.
    b_verified, b_sat, b_other = [], [], []
    if REC.is_file():
        for line in REC.read_text().splitlines():
            try:
                r = json.loads(line)
            except Exception:
                continue
            if r.get("phase") != "B":
                continue
            if r.get("status") == "UNSAT" and r.get("drat_trim") == "VERIFIED":
                b_verified.append(r.get("cube"))
            elif r.get("status") == "SAT":
                b_sat.append(r.get("cube"))
            else:
                b_other.append({str(r.get("cube")): [r.get("status"), r.get("drat_trim")]})
    summ = {
        "end_pt": pt(),
        "cubes": len(cubes),
        "A_counts": {k: len(v) for k, v in by.items()},
        "A_unsat": by.get("UNSAT", []),
        "A_sat": by.get("SAT", []),
        "A_unknown": by.get("UNKNOWN", []),
        "A_skipped": by.get("SKIPPED", []),
        "B_verified": b_verified,
        "B_sat": b_sat,
        "B_other": b_other,
        "base_sha256": sha(BASE),
        "cubes_sha256": sha(CUBES),
        "free_g": round(free_g(), 2),
    }
    (CNC / "kissat_summary.json").write_text(json.dumps(summ, indent=2) + "\n")
    log("HYBRID summary " + json.dumps(summ))

if __name__ == "__main__":
    main()
