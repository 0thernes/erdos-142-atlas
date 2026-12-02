# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Runs D2AS_complement.cpp (compiled as d2as_comp.exe) for N = 1..40 and compares each line with
# lab/astra_complement/census.tsv of the cut-off tree (read-only copy passed on the command line).
# Usage: py -3.12 D2AS_complement_check.py <census.tsv> <exe>
import subprocess, re, sys
rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1], encoding="utf-8")][1:]
bad = 0
for r in rows:
    n = int(r[0])
    out = subprocess.run([sys.argv[2], str(n)], capture_output=True, text=True).stdout.strip()
    m = re.match(r"N=(\d+) r3=(\d+) maximizers=(\d+) complement_APs min=(\d+) max=(\d+)", out)
    mine = tuple(map(int, m.groups())); theirs = (n, int(r[1]), int(r[2]), int(r[3]), int(r[4]))
    if mine != theirs:
        bad += 1; print("MISMATCH", mine, theirs)
print("rows", len(rows), "mismatches", bad)
