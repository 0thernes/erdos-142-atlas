"""Compile, replay every integer edge inequality and check the sharpness witnesses."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
GRAPH_SIZE = (14_273_328, 19_925_242)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def lf_digest(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def check_cycle(word):
    require(word and set(word) <= {"0", "1"}, "invalid binary witness")
    bits = list(map(int, word))
    size = len(bits)
    for start in range(size):
        for step in range(1, 20):
            require(not (bits[start] and bits[(start+step) % size]
                         and bits[(start+2*step) % size]), "illegal cyclic cutoff-19 triple")
    ones = sum(bits)
    marks = [sum(bit and not bits[(i-lag) % size] for i, bit in enumerate(bits))
             for lag in (27, 21)]
    return [size, ones, *marks, 8*size-27*ones]


def run(compiler):
    source = HERE / "phase.cpp"
    cases = ["1/1", "9/10", "--paired", "7/1", "6/1"]
    with tempfile.TemporaryDirectory() as temporary:
        executable = Path(temporary) / ("phase.exe" if os.name == "nt" else "phase")
        flags = ["-static"] if os.name == "nt" else []
        subprocess.run([compiler, "-std=c++17", "-O3", *flags, str(source),
                        "-o", str(executable)], check=True)
        stdout = subprocess.run([str(executable), *cases], capture_output=True, check=True,
                                text=True, encoding="ascii").stdout
    lines = iter(stdout.splitlines())
    tag, *fields = next(lines).split()
    graph = list(map(int, fields))
    require(tag == "graph" and tuple(graph[:2]) == GRAPH_SIZE and graph[3] == 104,
            "wrong cutoff-19 graph or base potential")
    certificates, obstructions = {}, {}
    mode = None
    for line in lines:
        tag, *fields = line.split()
        if tag == "mode":
            mode, = fields
        elif tag == "certificate":
            ratio, rounds, edges, min_slack, maximum = fields
            require(int(edges) == GRAPH_SIZE[1] and int(min_slack) == 0, "bad edge replay")
            certificates[mode] = {"coefficient": ratio, "rounds": int(rounds),
                                  "edges_checked": int(edges), "minimum_residual": int(min_slack),
                                  "maximum_potential": int(maximum)}
        elif tag == "counterexample":
            ratio, *numbers, word = fields
            values = check_cycle(word)
            require(values == list(map(int, numbers)), "cyclic counts disagree")
            size, ones, m27, m21, deficit = values
            if mode == "single":
                forced = Fraction(m27, deficit)
            else:
                forced = Fraction(6*size-21*ones+m21, deficit-m27)
            require(Fraction(ratio) < forced, "claimed coefficient is not refuted")
            obstructions[mode] = {"failed_candidate": ratio, "word": word, "period": size,
                                  "ones": ones, "marks_27": m27, "marks_21": m21,
                                  "deficit": deficit, "coefficient_required": str(forced)}
        else:
            raise ValueError("unexpected solver record: " + line)
    for mode, expected in (("single", 1), ("paired", 7)):
        require(Fraction(certificates[mode]["coefficient"]) == expected
                and Fraction(obstructions[mode]["coefficient_required"]) == expected,
                "sharp coefficient missing")
    return {"source_sha256_lf": lf_digest(source), "arguments": cases, "vertices": graph[0],
            "edges": graph[1], "base_rounds": graph[2], "base_maximum": graph[3],
            "certificates": certificates, "obstructions": obstructions,
            "cutoff_27_upper_single": str(Fraction(16, 55)),
            "cutoff_27_upper_paired": str(Fraction(16*7-12, 55*7-41))}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--write", action="store_true", help="replace the recorded result")
    args = parser.parse_args()
    result = run(args.compiler)
    record = HERE / "result.json"
    if args.write:
        record.write_bytes((json.dumps(result, indent=2) + "\n").encode("ascii"))
    else:
        require(result == json.loads(record.read_text(encoding="ascii")), "record disagrees")
    print("Checked 2 x 19,925,242 integer edge inequalities and 2 independent periodic witnesses.")
    print("Cutoff-27 upper bounds:", result["cutoff_27_upper_single"], result["cutoff_27_upper_paired"])
    print("result.json SHA-256 (LF):", lf_digest(record))
