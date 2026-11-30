"""Certify the first strict PSD gap and its seven induction seeds over the rationals."""

from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"astra_sa_blocks"))
from check import model, require, verify as verify_linear


def exact_psd(matrix):
    """Rational Schur elimination; a zero pivot must have zero remaining row."""
    a = [r.copy() for r in matrix]
    rank = 0
    for i in range(len(a)):
        pivot = a[i][i]
        require(pivot >= 0, f"negative PSD pivot {i}")
        if not pivot:
            require(not any(a[i][i+1:]), f"nonzero off-diagonal at zero pivot {i}")
            continue
        rank += 1
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k] -= a[j][i]*a[i][k]/pivot
    return rank


def feasible_psd(n,values,target):
    variables,rows = model(n)
    require(len(variables)==len(values), "moment vector has the wrong length")
    point = dict(zip(variables,values))
    for key,(terms,rhs) in rows.items():
        require(sum(co*point[v] for v,co in terms.items()) <= rhs, f"N={n} violates {key}")
    require(sum(values[:n])==target, f"N={n} wrong objective")
    matrix = [[F(0) for _ in range(n+1)] for _ in range(n+1)]
    matrix[0][0] = F(1)
    for i in range(n):
        matrix[0][i+1] = matrix[i+1][0] = matrix[i+1][i+1] = point[i,]
        for j in range(i):
            matrix[j+1][i+1] = matrix[i+1][j+1] = point[j,i]
    return exact_psd(matrix)


def check_upper(entry):
    n = entry["n"]
    variables,rows = model(n)
    t = entry["t"]
    rows["moment"] = ({v:2*t-1 if len(v)==1 else -2 for v in variables},t*t)
    denominator,terms = entry["dual"]
    require(denominator>0 and len({k for k,_ in terms})==len(terms), "incorrect dual encoding")
    weighted = Counter()
    rhs = F(0)
    for key,num in terms:
        require(isinstance(num,int) and num>0, "nonpositive dual multiplier")
        weight = F(num,denominator)
        coefficients,bound = rows[key]
        for v,c in coefficients.items():
            weighted[v] += weight*c
        rhs += weight*bound
    require(all(weighted[v]==int(len(v)==1) for v in variables), "incorrect dual column")
    require(rhs==F(entry["tangent_upper"])<F(4*n,7), f"N={n} strict upper failed")
    alpha = F(dict(terms)["moment"],denominator)
    slope,intercept = 2*t-1/alpha, rhs/alpha-t*t
    require(slope==F(entry["slope"]) and intercept==F(entry["intercept"]), "incorrect affine Q bound")
    for v in variables:
        linear = (weighted[v]-alpha*rows["moment"][0][v])/alpha
        require(linear==(1-slope if len(v)==1 else 2), "ordinary Q inequality column mismatch")
    if n==15:
        require((slope,intercept)==(F(9,2),34), "incorrect onset bound")
        # 2S^2-9S-68 = (2S-17)(S+4).
        require(F(17,2)<F(60,7), "onset gap")
        mass=F(60,7)
        require(3600-840*mass+49*(slope*mass+intercept)==-44, "incorrect negative direction")
    return rhs


def integral_maxima(limit):
    maxima = [0]*(limit+1)
    def append(n,word,points):
        maxima[n] = max(maxima[n],points)
        if n==limit:
            return
        append(n+1,word<<1,points)
        for d in range(1,n//2+1):
            if (word>>(d-1)) & (word>>(2*d-1)) & 1:
                break
        else:
            append(n+1,(word<<1)|1,points+1)
    append(0,0,0)
    return maxima


def main(upper):
    linear=json.loads((HERE.parent/"astra_sa_blocks"/"certificates.json").read_text(encoding="ascii"))
    targets = {b["n"]:verify_linear(b) for b in linear["blocks"]}
    targets.update({1:F(1),2:F(2),18:F(72,7),19:F(76,7),20:F(80,7)})
    small=json.loads((HERE/"small_witnesses.json").read_text(encoding="ascii"))
    for n in (8,10):
        denominator,nums=small[str(n)]
        rank=feasible_psd(n,[F(x,denominator) for x in nums],targets[n])
        require(rank=={8:7,10:11}[n], "incorrect witness rank")
    for n in (7,9,11,12,13,14):
        variables,_=model(n)
        values=[F(4 if len(v)==1 or (v[0]-v[-1])%7==0 else 2,7) for v in variables]
        feasible_psd(n,values,targets[n])
    entries=json.loads(upper.read_text(encoding="ascii"))
    require([e["n"] for e in entries]==list(range(15,22)), "missing induction seed")
    for e in entries: check_upper(e)
    maxima=integral_maxima(20)
    same=[n for n in range(1,21) if maxima[n]==targets[n]]
    require(same==[1,2,3,4,5,6,7,14], "integral equality census mismatch")
    print("Full LP = fully lifted PSD optimum for N=1..14; strict PSD gap for every N>=15.")
    print("At N=15, Q <= 34+(9/2)S and Q >= S^2 give G(15) <= 17/2 < 60/7.")
    print("Integral equality among N=1..20:",", ".join(map(str,same)))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upper",type=Path,default=HERE/"dual_bounds.json")
    main(parser.parse_args().upper)
