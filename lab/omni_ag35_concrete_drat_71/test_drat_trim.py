"""Test B=53 WITH |z=4|>=16 + drat-trim.exe verification on first 5 pairs."""
import time, subprocess, tempfile, os
from pathlib import Path
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import CNF

DRAT_TRIM = r"L:\Erdos 142\07_Scripts_Logs_and_Tooling\Toolchain_Helpers\e142-upper-replay-tools\drat-trim.exe"

# Quick geometry setup
pts2 = [(x, y) for x in range(5) for y in range(5)]
p2idx = {p: i for i, p in enumerate(pts2)}
lines2 = ([[p2idx[(x, y)] for x in range(5)] for y in range(5)] +
          [[p2idx[(x, y)] for y in range(5)] for x in range(5)] +
          [[p2idx[(x, (m * x + b) % 5)] for x in range(5)] for m in range(1, 5) for b in range(5)])
clauses2 = [[i + 1 for i in ln] for ln in lines2]
clauses2.extend(CardEnc.atmost(lits=list(range(1, 26)), bound=9, top_id=25, encoding=EncType.seqcounter).clauses)
blockers9 = []
with Cadical195(bootstrap_with=clauses2) as s:
    while s.solve():
        m = s.get_model()
        mask = sum((1 << i) for i in range(25) if m[i] > 0)
        blockers9.append(mask)
        s.add_clause([-(i + 1) for i in range(25) if (mask >> i) & 1])

pts3 = [(x, y, z) for z in range(5) for x in range(5) for y in range(5)]
p3idx = {p: i for i, p in enumerate(pts3)}
lines3 = sorted({tuple(sorted(p3idx[((x + t*dx) % 5, (y + t*dy) % 5, (z + t*dz) % 5)] for t in range(5)))
                 for (x, y, z) in pts3 for dx in range(5) for dy in range(5) for dz in range(5) if (dx, dy, dz) != (0, 0, 0)})

b0, b1 = blockers9[0], blockers9[1]
for add_ge16 in [False, True]:
    t0 = time.time()
    clauses = []
    for ln in lines3:
        hit = False; rem = []
        for idx in ln:
            if idx < 25:
                if (b0 >> idx) & 1: hit = True; break
            elif idx < 50:
                if (b1 >> (idx - 25)) & 1: hit = True; break
            else:
                rem.append(idx - 49)
        if not hit:
            clauses.append(rem)
    top = 75
    c2 = CardEnc.atmost(lits=list(range(1, 26)), bound=9, top_id=top, encoding=EncType.seqcounter)
    clauses.extend(c2.clauses); top = c2.nv
    c3 = CardEnc.atmost(lits=list(range(26, 51)), bound=10, top_id=top, encoding=EncType.seqcounter)
    clauses.extend(c3.clauses); top = c3.nv
    c34 = CardEnc.atmost(lits=list(range(26, 76)), bound=26, top_id=top, encoding=EncType.seqcounter)
    clauses.extend(c34.clauses); top = c34.nv
    if add_ge16:
        c4 = CardEnc.atleast(lits=list(range(51, 76)), bound=16, top_id=top, encoding=EncType.seqcounter)
        clauses.extend(c4.clauses); top = c4.nv
    with Cadical195(bootstrap_with=clauses, with_proof=True) as s:
        sat = s.solve()
        proof = s.get_proof()
    dt_sat = time.time() - t0
    # Verify with drat-trim.exe!
    with tempfile.TemporaryDirectory() as td:
        cnf_p = os.path.join(td, "test.cnf")
        drat_p = os.path.join(td, "test.drat")
        CNF(from_clauses=clauses).to_file(cnf_p)
        with open(drat_p, "w") as f:
            f.write("\n".join(proof) + "\n")
        t1 = time.time()
        proc = subprocess.run([DRAT_TRIM, cnf_p, drat_p], capture_output=True, text=True)
        dt_trim = time.time() - t1
        verified = "s VERIFIED" in proc.stdout
    print(f"add_ge16={str(add_ge16):5s}: sat={sat}, sat_time={dt_sat:.3f}s, trim_time={dt_trim:.3f}s, drat_lines={len(proof)}, drat_trim_rc={proc.returncode}, verified={verified}")
