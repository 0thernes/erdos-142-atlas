#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Formally verified replay of the Grok G2 UNSAT certificates (r_k(N) upper bounds).

For every nontrivial row of ../g2_k{3,4,5,6}.jsonl:
  1. rebuild the CNF with ../g2_sat_cert.py's encoding and check its SHA-256 against the row;
  2. regenerate the DRUP proof with the same solver (pysat glucose4) and compare its SHA-256
     with the archived proof digest (a match means this is the archived proof byte for byte);
  3. convert DRUP -> LRAT with drat-trim (-L), which also checks the proof;
  4. check the LRAT proof with cake_lpr, the CakeML checker whose correctness is proved in HOL4
     (verified down to machine code); only "s VERIFIED UNSAT" counts.
One JSON line per instance is appended to results.jsonl (checkpointed; reruns skip done rows).
Proof files are deleted after checking (they are large and reproducible).
Usage: lrat_replay.py WORKER NWORKERS"""
import hashlib, json, os, subprocess, sys, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from g2_sat_cert import cnf  # noqa: E402
from pysat.solvers import Solver  # noqa: E402
DT = "/workspace/tools/drat-trim/drat-trim"
CAKE = "/workspace/tools/cake_lpr/cake_lpr"
OUT = HERE / "results.jsonl"
TMP = Path("/workspace/erdos142/tmp_lrat"); TMP.mkdir(exist_ok=True)

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()

def rows():
    out = []
    for k in (3, 4, 5, 6):
        for line in open(HERE.parent / f"g2_k{k}.jsonl"):
            r = json.loads(line)
            if "cnf_sha256" in r: out.append(r)
    return sorted(out, key=lambda r: r.get("unsat_s", 0) + r.get("drat_trim_s", 0))

def main(w, nw):
    done = set()
    if OUT.exists():
        for line in open(OUT):
            j = json.loads(line); done.add((j["k"], j["N"]))
    for i, r in enumerate(rows()):
        if i % nw != w or (r["k"], r["N"]) in done: continue
        k, N, T = r["k"], r["N"], r["claimed_r"] + 1
        base = TMP / f"k{k}_n{N}"
        f = cnf(k, N, T); f.to_file(str(base) + ".cnf")
        rec = {"k": k, "N": N, "claimed_r": r["claimed_r"], "threshold": T}
        rec["cnf_sha256_match"] = sha(str(base) + ".cnf") == r["cnf_sha256"]
        t = time.time()
        with Solver(name="glucose4", bootstrap_with=f.clauses, with_proof=True) as s:
            assert not s.solve(); pr = s.get_proof()
        Path(str(base) + ".drup").write_text("\n".join(pr) + "\n")
        del pr
        rec["solve_s"] = round(time.time() - t, 2)
        rec["drup_sha256_match"] = sha(str(base) + ".drup") == r["proof_sha256"]
        t = time.time()
        p = subprocess.run([DT, str(base) + ".cnf", str(base) + ".drup", "-L", str(base) + ".lrat", "-t", "40000"],
                           capture_output=True, text=True)
        rec["drat_trim_s"] = round(time.time() - t, 2)
        rec["drat_trim"] = "VERIFIED" if "s VERIFIED" in p.stdout else "FAIL"
        if rec["drat_trim"] == "VERIFIED":
            rec["lrat_sha256"] = sha(str(base) + ".lrat")
            rec["lrat_bytes"] = os.path.getsize(str(base) + ".lrat")
            t = time.time()
            c = subprocess.run([CAKE, str(base) + ".cnf", str(base) + ".lrat", "--CML_HEAP_SIZE=2048", "--CML_STACK_SIZE=256"], capture_output=True, text=True)
            rec["cake_lpr_s"] = round(time.time() - t, 2)
            rec["cake_lpr"] = c.stdout.strip().splitlines()[-1] if c.stdout.strip() else ("rc=%d %s" % (c.returncode, c.stderr[-200:]))
        for ext in (".drup", ".lrat", ".cnf"):
            try: os.remove(str(base) + ext)
            except FileNotFoundError: pass
        with open(OUT, "a") as o: o.write(json.dumps(rec) + "\n")
        print(json.dumps(rec), flush=True)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
