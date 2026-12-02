#!/usr/bin/env python3
"""Add the r3(211)=43 endpoint units x_1, x_212 to the gen_cnf.py 212 44 instance.
Usage: make_sb.py base.cnf out.cnf"""
import sys
src, dst = sys.argv[1], sys.argv[2]
lines = open(src).read().splitlines(True)
hdr = next(i for i, l in enumerate(lines) if l.startswith("p cnf"))
nv, nc = map(int, lines[hdr].split()[2:4])
with open(dst, "w") as f:
    f.write("c r3_212 T=44 strengthened encoding\n")
    f.write("c units x_1, x_212 forced by r3(211)=43 (omit either end: subset of an interval of length 211)\n")
    f.write("c base: gen_cnf.py 212 44 b003002 (prefix counters + interval bounds + reflection)\n")
    f.write("c added unit clauses: [1, 212]\n")
    f.write(f"p cnf {nv} {nc + 2}\n1 0\n212 0\n")
    f.writelines(l for i, l in enumerate(lines) if i != hdr and not l.startswith("c"))
