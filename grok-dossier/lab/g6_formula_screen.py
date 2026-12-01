# SPDX-License-Identifier: Apache-2.0
"""Grok seat lab G6: a 'fake-proof' screen for candidate formulas F(N) ~ r_3(N).
Candidates are taken in the family  F(N) = N * exp(-(a L^theta + b log L)),  L = ln N,
a>=0, 0<=theta<=1, b real.  Every genuine answer to #142 (k=3) must satisfy all proved
bounds, which reduce to EXACT asymptotic rules on (a, theta, b):
  (KM)  Kelley-Meka [proved]: F = o(N/(log N)^C) for all C   <=> a>0 and theta>0
  (RAG) Raghavan Thm 1.4 [unrefereed preprint]: deficit >= c (L/log L)^(1/6), some c>0
        <=> theta>1/6, or theta=1/6 (since L^(1/6) >= (L/log L)^(1/6))
  (EHPS) [proved]: deficit <= (C_E+o(1)) sqrt(L), C_E = 2 sqrt(ln2 * log2(24/7)) = 2.220039 (Behrend 1946: 2 sqrt(2 ln2) = 2.354820)
        <=> theta<1/2, or theta=1/2 and a<=C_E
  (SZ)  r = o(N) and r = N^(1-o(1))   <=> deficit -> inf and deficit = o(L): theta<1 or (theta=1,a=0)
A candidate failing any rule is refuted; passing proves NOTHING (necessary screen only).
Note the rules are exact: no finite-N numerics are used (a finite-N test of 'o(N/log^C N)'
is meaningless - an earlier draft of this script made exactly that mistake and was fixed)."""
import math, json
CE=2*math.sqrt(math.log(2)*math.log2(24/7))
def screen(a,theta,b=0.0):
    v=[]
    if not (a>0 and theta>0): v.append("refuted by Kelley-Meka (#140 proved)")
    if not (a>0 and theta>=1/6): v.append("refuted by Raghavan Thm 1.4 (if the preprint is correct)")
    if theta>0.5 or (theta==0.5 and a>CE): v.append("refuted by EHPS lower bound")
    if theta>1 or (theta==1 and a>0): v.append("refuted: not N^(1-o(1)) (Behrend)")
    return v
cands=[("N/log N",0,0,1),("N/(log N)^100",0,0,100),("N exp(-(log N)^0.1)",1,0.1,0),
       ("N exp(-(log N)^(1/6))",1,1/6,0),("N exp(-sqrt(log N))",1,0.5,0),("N exp(-2.1 sqrt(log N))",2.1,0.5,0),
       ("N exp(-2.3 sqrt(log N))",2.3,0.5,0),("N exp(-(log N)^0.6)",1,0.6,0),("N^0.99",0.01,1,0),
       ("EHPS shape N exp(-2.2200 sqrt(log N))",2.2200,0.5,0),("Behrend-1946 shape N exp(-2.3548 sqrt(log N))",2.3548,0.5,0),("N exp(-(log N)^(1/3)) (Rankin k=5 shape)",1,1/3,0)]
out={"C_EHPS_natural":CE,"results":[]}
for name,a,t,b in cands:
    v=screen(a,t,b); out["results"].append({"candidate":name,"a":a,"theta":t,"b":b,"verdict":v or ["passes necessary screen (proves nothing)"]})
    print(f"{name:44s} -> {'; '.join(v) or 'passes necessary screen (proves nothing)'}")
json.dump(out,open("g6_formula_screen.json","w"),indent=1)
