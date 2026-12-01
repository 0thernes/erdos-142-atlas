"""Compare both Lean clause families with the archived G2 formulas and checker receipts."""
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


def validate_counter(n, target, exported):
    var_count, rows = exported
    reference, cells = counter(n, target)
    need(var_count == n + len(cells), f"Counter variable count differs at {(n, target)}")
    expected_rows = [" ".join(map(str, row)) + " 0" for row in reference]
    need(rows == expected_rows, f"Counter clause, polarity or ordering differs at {(n, target)}")


def lean_counters(requests):
    cmd = ["lake", "env", "lean", "--run", "ExportG2Counter.lean",
           *(f"{n}:{t}" for n, t in sorted(requests))]
    proc = subprocess.run(cmd, cwd=LEAN, capture_output=True, check=True, text=True, encoding="utf-8")
    grouped = {}
    rows = None
    for line in proc.stdout.splitlines():
        if line.startswith("@ "):
            n, target, var_count = map(int, line.split()[1:])
            need((n, target) not in grouped, f"Duplicate counter {(n, target)}")
            rows = []
            grouped[n, target] = var_count, rows
        else:
            need(rows is not None and line.endswith(" 0"), f"Invalid counter clause: {line}")
            rows.append(line)
    need(set(grouped) == requests, "Incomplete or unexpected exported counters")
    for (n, target), exported in grouped.items():
        validate_counter(n, target, exported)
    return grouped


def digest(ap_rows, exported):
    var_count, counter_rows = exported
    header = f"p cnf {var_count} {len(ap_rows) + len(counter_rows)}"
    text = "\n".join([header, *ap_rows, *counter_rows, ""])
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
    subprocess.run(["lake", "build", "ProgressionClauses", "G2SequentialCounter"], cwd=LEAN, check=True)
    rows = lean_rows()
    original = index([entry for k in CASES for entry in records(LAB / f"g2_k{k}.jsonl")])
    audit = index(records(LAB / "verified_sat/results.jsonl"))
    expected = {(k, n) for k, last in CASES.items() for n in range(1, last + 1)}
    need(set(rows) == set(original) == expected, "Missing or unexpected finite case")
    # Check both simplified encodings as well as every archived nontrivial threshold.
    requests = {(case["N"], case["claimed_r"] + 1) for case in original.values()
                if case["claimed_r"] < case["N"]}
    boundaries = {(n, target) for n in range(1, 10) for target in (1, n)}
    counters = lean_counters(requests | boundaries)
    tested = set()
    total = total_counter = 0
    for key, case in original.items():
        k, n = key
        target = case["claimed_r"] + 1
        if target > n:
            need(case.get("unsat") == "trivial (T>N)" and key not in audit, f"Unexpected trivial case {key}")
            continue
        exported = counters[n, target]
        need(digest(rows[key], exported) == case["cnf_sha256"], f"Formula differs at {key}")
        validate_receipt(case, audit[key])
        tested.add(key)
        total += len(rows[key])
        total_counter += len(exported[1])
    need(set(audit) == tested and len(tested) == 312, "Receipt coverage differs")
    key = (3, 3)
    ap_rows = rows[key]
    need(ap_rows == ["-1 -2 -3 0"], "First nontrivial case differs")
    for mutation in ([], [ap_rows[0].replace("-1", "1")]):
        need(digest(mutation, counters[3, 3]) != original[key]["cnf_sha256"], "Undetected clause mutation")
    try:
        validate_receipt(original[key], {**audit[key], "cake_lpr": "UNVERIFIED"})
    except ValueError:
        pass
    else:
        raise ValueError("Undetected invalid checker verdict")
    # On a genuine interior target, falsify a carry literal, permute rows and alter the header.
    key = (3, 8)
    n, target = key[1], original[key]["claimed_r"] + 1
    var_count, counter_rows = counters[n, target]
    need(1 < target < n - 1 and counter_rows[1].startswith("-"), "Missing interior carry clause")
    mutations = [(var_count, [counter_rows[0], counter_rows[1][1:], *counter_rows[2:]]),
                 (var_count, [counter_rows[1], counter_rows[0], *counter_rows[2:]]),
                 (var_count + 1, counter_rows)]
    for mutated in mutations:
        need(digest(rows[key], mutated) != original[key]["cnf_sha256"], "Undetected DIMACS mutation")
        try:
            validate_counter(n, target, mutated)
        except ValueError:
            pass
        else:
            raise ValueError("Undetected counter mutation")

    print(f"Matched {len(tested)} archived CNF SHA-256 values using {total:,} Lean progression clauses "
          f"and {total_counter:,} Lean sequential-counter clauses.")
    print("Matched 312 recorded CakeML verdicts and distinguished 14 trivial thresholds. "
          "All six mutation controls passed.")


if __name__ == "__main__":
    main()
