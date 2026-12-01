"""Verify a cyclic search transcript, target witness and small search controls."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent


def valid(word, cutoff):
    return all(any(word[(a+i*d) % len(word)] == "0" for i in range(4))
               for a in range(len(word)) for d in range(1, cutoff+1))


def brute(period, cutoff, weight):
    for subset in combinations(range(period), weight):
        ones = set(subset)
        if all(any((a+i*d) % period not in ones for i in range(4))
               for a in ones for d in range(1, cutoff+1)):
            return True
    return False


def search(executable, n, d, w, cap):
    return subprocess.check_output([str(executable), str(n), str(d), str(w), str(cap)],
                                   text=True).strip()


def controls(executable):
    count = 0
    for p in range(1, 13):
        for d in {1, p, max(1,p//3)}:
            for w in range(1,p+1):
                row = search(executable,p,d,w,10**6).split()
                expected = brute(p,d,w)
                if row[3] != ("WITNESS" if expected else "EXHAUSTED"):
                    raise ValueError(f"Small exhaustive disagreement: {p}, {d}, {w}")
                if expected and (row[5].count("1") != w or not valid(row[5],d)):
                    raise ValueError("Invalid positive control")
                count += 1
    if "LIMIT" not in search(executable,78,22,32,1).split():
        raise ValueError("Budget exhaustion was reported as a completed search")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", type=Path, help="check small cases against independent enumeration")
    parser.add_argument("--replay", action="store_true", help="also reproduce all published rows")
    args = parser.parse_args()
    if args.replay and not args.solver:
        parser.error("--replay requires --solver")
    rows = (HERE/"periods.tsv").read_text(encoding="ascii").splitlines()[1:]
    periods = []
    winners = []
    for row in rows:
        period, cutoff, weight, status, nodes, word = row.split("\t")
        p,d,w,v = map(int,(period,cutoff,weight,nodes))
        if d != 22 or w != 11*p//27+1 or not 0 < v <= 250000000:
            raise ValueError(f"Wrong search parameters at period {p}")
        periods.append(p)
        if status == "WITNESS":
            if len(word) != p or set(word) - {"0","1"} or word.count("1") != w or not valid(word,d):
                raise ValueError(f"False witness at period {p}")
            winners.append((p, Fraction(w,p)))
            if p == 78:
                if any(word == word[t:]+word[:t] for t in range(1,p)):
                    raise ValueError("Unexpected shorter period")
                if valid(word,23):
                    raise ValueError("Expected a step-23 progression")
        elif status not in ("EXHAUSTED", "LIMIT") or word != "-" or (status == "LIMIT" and v != 250000000):
            raise ValueError(f"Malformed termination at period {p}")
        if args.replay and search(args.solver.resolve(),p,d,w,250000000) != row:
            raise ValueError(f"Replay differs at period {p}")
    if periods != list(range(1,97)) or (78, Fraction(16,39)) not in winners:
        raise ValueError("Incomplete published sweep")
    prior_path = HERE.parents[1]/"grok-dossier/lab/prefix_cert/cyclic_lower_k4_D22.jsonl"
    prior = [json.loads(line) for line in prior_path.read_text(encoding="utf-8").splitlines()]
    if [r["P"] for r in prior] != list(range(23,49)):
        raise ValueError("Incomplete prior SAT sweep")
    for old in prior:
        p, d, w, status, _, _ = rows[old["P"]-1].split()
        if (int(p),int(d),int(w),status,old["status"]) != (old["P"],old["D"],old["w"],"EXHAUSTED","UNSAT"):
            raise ValueError(f"Disagreement with SAT solver at period {p}")
    if args.solver:
        print(f"{controls(args.solver.resolve())} independently enumerated small controls passed.")
    print(f"Checked {len(rows)} records; strictly improving witnesses: {winners}")


if __name__ == "__main__":
    main()
