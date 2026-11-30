"""Build the independent upper verifier and audit Neon's pinned periodic witness."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REVISION = "e8e976c9fa157e8b7c5eb99f097176b361640400"
RECORD_PATH = "neon4-dossier/lab/results/beta_exact_rust.jsonl"
INPUT_SHA256 = "8858a6ceb2434e0c3772366574fc93035e563c467fc1ffda0cf78db4e609a83c"


def main():
    raw = subprocess.check_output(["git", "show", f"{REVISION}:{RECORD_PATH}"], cwd=ROOT)
    if hashlib.sha256(raw).hexdigest() != INPUT_SHA256:
        raise ValueError("unexpected JSONL input digest")
    records = (json.loads(line) for line in raw.splitlines())
    (record,) = (row for row in records if (row["k"], row["D"]) == (3, 19))
    word = record["word"]
    if len(word) != 27 or word.count("1") != 8 or set(word) != {"0", "1"}:
        raise ValueError("periodic density differs from 8/27")
    tested = 0
    for step in range(1, 27):
        for start in range(27):
            if all(word[(start + j*step) % 27] == "1" for j in range(3)):
                raise ValueError(f"forbidden triple at start {start} and step {step}")
            tested += 1
    residues = [i for i, bit in enumerate(word) if bit == "1"]
    if not all(word[(residues[0] + 27*j) % 27] == "1" for j in range(3)):
        raise ValueError("missing step-27 progression")

    with tempfile.TemporaryDirectory(prefix="erdos142-plateau-") as temp:
        executable = Path(temp) / ("audit.exe" if os.name == "nt" else "audit")
        compiler = os.environ.get("CXX", "g++")
        subprocess.run([compiler, "-std=c++17", "-O3", str(HERE / "audit.cpp"), "-o", str(executable)],
                       cwd=temp, check=True)
        upper = subprocess.check_output([str(executable)], cwd=temp, text=True).strip()

    expected = (f"all inequalities pass; V={record['vertices']} E={record['edges']} "
                f"synchronous rounds=129 maximum h={record['max_potential']} "
                f"h[0]={record['prefix_excess_h0']}")
    if upper != expected:
        raise ValueError(f"unexpected upper verifier output: {upper}")
    print(f"Neon revision {REVISION}")
    print(f"JSONL SHA-256 {INPUT_SHA256}")
    print(f"period 27, eight ones at zero-based residues {residues}")
    print(f"{tested} start/step tests passed; first positive progression step 27")
    print(upper)
    print("beta_3([D]) = 8/27 for D=19 through 26 inclusive")


if __name__ == "__main__":
    main()
