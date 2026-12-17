"""Independent forward-coordinate check of the diagnostics in Escape.tex."""
from fractions import Fraction
import hashlib
from pathlib import Path

def tree(period):
    by_length = [0]*127
    bits = []
    steps = [d for d in range(1, 15) if d != period]
    def visit(score):
        n = len(bits)
        by_length[n] += 1
        if n == 126:
            raise ValueError("surviving prefix")
        for b in (0,1):
            if period and n >= period and bits[n-period] != b:
                continue
            if score + 17*b <= 8:
                continue
            if b and any(n >= 3*d and bits[n-d] and bits[n-2*d] and bits[n-3*d] for d in steps):
                continue
            bits.append(b)
            visit(score+17*b-8)
            bits.pop()
    visit(0)
    return sum(by_length), max(i for i, v in enumerate(by_length) if v), by_length[-1]

def main():
    for case, counts in [(12,(825,20,0)), (13,(1139,23,0)), (14,(1865,23,0)), (0,(214441,125,0))]:
        if tree(case) != counts:
            raise ValueError(case)
        print("period", case or ">=15", "nodes, height, survivors", *counts)
    for p, x, n, a, d in [(17,29719,8,0,17), (56,1255889009336759,27,1,12),
                          (140,709044500653746165852195990894972380557786,66,1,14)]:
        support = {i for i in range(p) if x >> i & 1}
        first = next((j,i) for j in range(1,p+1) for i in range(p)
                     if all((i+t*j)%p in support for t in range(4)))
        if len(support) != n or x >= 2**p or first != (d,a):
            raise ValueError(p)
        print("period", p, "density", Fraction(n,p), "excess", Fraction(n,p)-Fraction(8,17),
              "first step and start", *first)
    for ext in ("lean","tex","pdf"):
        f = Path(__file__).resolve().with_name("Escape."+ext)
        blob = f.read_bytes()
        oid = hashlib.sha1(b"blob "+str(len(blob)).encode()+b"\0"+blob).hexdigest()
        print(f.name, hashlib.sha256(blob).hexdigest(), "swh:1:cnt:"+oid)

if __name__ == "__main__":
    main()
