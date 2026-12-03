import json, subprocess, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
certs = {c["p"]: c for c in json.loads((ROOT / "results" / "cyclic_l2_sos_certs.json").read_text())}

for p in [5, 7, 11, 13]:
    c = certs[p]
    inv = ", ".join(str(x) for x in ([0] + [pow(a, -1, p) for a in range(1, p)]))
    fmt = lambda x: f"({x})" if x < 0 else str(x)
    cv = ", ".join(fmt(x) for x in c["c_vec"])
    b0 = ", ".join("#[" + ", ".join(fmt(x) for x in v) + "]" for v in c["blk0_vecs"])
    b1 = ", ".join("#[" + ", ".join(fmt(x) for x in v) + "]" for v in c["blk1_vecs"])
    l2n, l2d, cap = c["exact_ub_l2_num"], c["exact_ub_l2_den"], c["floor_cap3_proved"]
    code = (
        "import NeonSpectralSos.Lasserre2CyclicFast\n"
        "open NeonSpectralSos\n"
        "set_option maxRecDepth 20000\n"
        "set_option maxHeartbeats 4000000\n"
        f"def c{p} : CyclicSosCert := {{ p := {p}, invTab := #[{inv}], cVec := #[{cv}], blk0 := [{b0}], blk1 := [{b1}] }}\n"
        f"theorem ok{p} : verifyCertBothFast c{p} ({l2n}) ({l2d}) {cap} = true := rfl\n"
    )
    t0 = time.perf_counter()
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=str(ROOT / "lean"),
        input=code,
        capture_output=True,
        text=True,
        timeout=60,
    )
    dt = time.perf_counter() - t0
    print(f"p={p:2d}: rc={r.returncode} time={dt:.2f}s out={r.stdout.strip()[:160]} err={r.stderr.strip()[:160]}")
