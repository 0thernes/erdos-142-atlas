# SPDX-License-Identifier: Apache-2.0
"""Grok seat lab G4: 'one step past the extremum' - the opposite/supersaturation lens.
For each N, m(N,t) = min number of 3-APs (d>0) in a subset of [N] of size r_3(N)+t, t=1,2.
Solved exactly with OR-tools CP-SAT (optimality proven by the solver; status recorded)
and the optimal sets re-checked in pure Python.  Question tested: is one extra element
always 'cheap' (m(N,1)=1)?  If m(N,1)>1 for some N, extremal sets are 'locked'."""
import sys, json, time
from ortools.sat.python import cp_model
R={int(x.split()[0]):int(x.split()[1]) for x in open("bA003002.txt") if len(x.split())==2}
def aps(N): return [(a,a+d,a+2*d) for d in range(1,(N-1)//2+1) for a in range(1,N-2*d+1)]
def count(S):
    S=set(S); return sum(1 for (a,b,c) in aps(max(S)) if a in S and b in S and c in S)
def solve(N,T,tl=600):
    m=cp_model.CpModel(); x={i:m.NewBoolVar(f"x{i}") for i in range(1,N+1)}
    y=[]
    for (a,b,c) in aps(N):
        v=m.NewBoolVar(""); m.AddBoolOr([x[a].Not(),x[b].Not(),x[c].Not(),v]); y.append(v)
    m.Add(sum(x.values())==T); m.Minimize(sum(y))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=2
    st=s.Solve(m); S=[i for i in x if s.Value(x[i])]
    return s.StatusName(st), int(s.ObjectiveValue()), int(s.BestObjectiveBound()), S
out=[]
for N in range(int(sys.argv[1]),int(sys.argv[2])+1):
    rec={"N":N,"r":R[N]}
    for t in (1,2):
        T=R[N]+t
        if T>N: continue
        t0=time.time(); st,ob,lb,S=solve(N,T); 
        assert count(S)==ob and len(S)==T
        rec[f"t{t}"]={"status":st,"min_APs":ob,"bound":lb,"set":S,"s":round(time.time()-t0,2)}
    print(json.dumps({k:(v if not isinstance(v,dict) else {kk:vv for kk,vv in v.items() if kk!='set'}) for k,v in rec.items()}),flush=True)
    out.append(rec); json.dump(out,open(f"g4_supersat_{sys.argv[1]}_{sys.argv[2]}.json","w"))
