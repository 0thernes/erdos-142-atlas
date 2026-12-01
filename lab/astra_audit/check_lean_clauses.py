"""Bind the Lean progression rows, both archived hash tables and the 312 G2 records."""
import hashlib
import json
import subprocess
from pathlib import Path

from verify_grok_encoding import counter

ROOT = Path(__file__).resolve().parents[2]
LAB = ROOT / "grok-dossier/lab"
LEAN = ROOT / "lean"
CASES = {3: 77, 4: 67, 5: 102, 6: 80}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def records(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]


def index(records):
    result = {(row["k"], row["N"]): row for row in records}
    need(len(result) == len(records), "Duplicate result for one k and N")
    return result


def lean_rows():
    subprocess.run(["lake", "build", "ProgressionClauses"], cwd=LEAN, check=True)
    proc = subprocess.run(["lake", "env", "lean", "--run", "ExportProgressionClauses.lean"],
                          cwd=LEAN, capture_output=True, check=True, text=True, encoding="utf-8")
    grouped = {}
    for line in proc.stdout.splitlines():
        if line.startswith("@ "):
            key = tuple(map(int, line.split()[1:]))
            need(key not in grouped, f"Duplicate marker {key}")
            rows = grouped[key] = []
        else:
            need(line.startswith("-") and line.endswith(" 0"), f"Invalid clause: {line}")
            rows.append(line)
    return grouped


def digest(n, threshold, ap_rows):
    rest, aux = counter(n, threshold)
    clauses = [*ap_rows, *[" ".join(map(str, row)) + " 0" for row in rest]]
    text = "\n".join([f"p cnf {n + len(aux)} {len(clauses)}", *clauses, ""])
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def validate_receipt(case, audit):
    need(audit["claimed_r"] == case["claimed_r"] and audit["threshold"] == case["claimed_r"] + 1,
         "Different threshold in solver and checker records")
    need(audit["cnf_sha256_match"] is True and audit["drup_sha256_match"] is True,
         "Failed recorded input/proof digest")
    need(audit["cake_lpr"] == "s VERIFIED UNSAT" and audit["drat_trim"] == "VERIFIED",
         "Missing affirmative checker verdict")
    need(audit["lrat_bytes"] > 0 and len(bytes.fromhex(audit["lrat_sha256"])) == 32, "Invalid LRAT receipt")


def main():
    rows = lean_rows()
    original = index([entry for k in CASES for entry in records(LAB / f"g2_k{k}.jsonl")])
    audit = index(records(LAB / "verified_sat/results.jsonl"))
    expected = {(k, n) for k, last in CASES.items() for n in range(1, last + 1)}
    need(set(rows) == set(original) == expected, "Missing or unexpected finite case")
    tested = set()
    total = 0
    for key, case in original.items():
        k, n = key
        target = case["claimed_r"] + 1
        if target > n:
            need(case.get("unsat") == "trivial (T>N)" and key not in audit, f"Unexpected trivial case {key}")
            continue
        need(digest(n, target, rows[key]) == case["cnf_sha256"], f"Formula differs at {key}")
        validate_receipt(case, audit[key])
        tested.add(key)
        total += len(rows[key])
    need(set(audit) == tested and len(tested) == 312, "Receipt coverage differs")
    key = (3, 3)
    ap_rows = rows[key]
    need(ap_rows == ["-1 -2 -3 0"], "First nontrivial case differs")
    for mutation in ([], [ap_rows[0].replace("-1", "1")]):
        need(digest(3, 3, mutation) != original[key]["cnf_sha256"], "Undetected clause mutation")
    try:
        validate_receipt(original[key], {**audit[key], "cake_lpr": "UNVERIFIED"})
    except ValueError:
        pass
    else:
        raise ValueError("Undetected invalid checker verdict")
    print(f"Matched all {len(tested)} archived CNF SHA-256 values using {total:,} Lean-generated AP clauses.")
    print("Matched 312 recorded CakeML verdicts and distinguished 14 trivial thresholds; all 3 mutation controls passed.")


if __name__ == "__main__":
    main()
