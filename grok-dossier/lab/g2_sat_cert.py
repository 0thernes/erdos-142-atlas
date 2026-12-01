# SPDX-License-Identifier: Apache-2.0
"""Grok seat lab G2: independent SAT re-derivation of r_k(N) with DRUP/DRAT UNSAT
certificates checked by drat-trim.  For each N: (a) SAT: find a k-AP-free set of size
r(N) (witness re-checked in pure Python); (b) UNSAT: no k-AP-free set of size r(N)+1,
proof emitted by the solver and checked by drat-trim (an independent checker).
Encoding: x_i <-> i in A; clause (-x_a v -x_{a+d} v ... ) for every k-AP in [N];
cardinality sum x_i >= T via pysat CardEnc seqcounter (no symmetry breaking, no
external lemmas, so each certificate stands alone).
Usage: python g2_sat_cert.py k Nmin Nmax"""
import sys, json, time, hashlib, subprocess, os
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Solver
DT="/workspace/tools/drat-trim/drat-trim"
def aps(k,N):
    for d in range(1,(N-1)//(k-1)+1):
        for a in range(1,N-(k-1)*d+1):
            yield [a+i*d for i in range(k)]
def cnf(k,N,T):
    f=CNF()
    for ap in aps(k,N): f.append([-x for x in ap])
    enc=CardEnc.atleast(lits=list(range(1,N+1)),bound=T,top_id=N,encoding=EncType.seqcounter)
    f.extend(enc.clauses); return f
def free(k,S):
    S=set(S)
    for a in S:
        for b in S:
            if b>a:
                d=b-a
                if all(a+i*d in S for i in range(k)): return False
    return True
def run(k,N,r):
    rec={"k":k,"N":N,"claimed_r":r}
    if r>0:
        f=cnf(k,N,r)
        with Solver(name="cadical195",bootstrap_with=f.clauses) as s:
            t=time.time(); ok=s.solve(); rec["sat_s"]=round(time.time()-t,3)
            assert ok; m=s.get_model(); W=[i for i in range(1,N+1) if m[i-1]>0]
        assert len(W)>=r and free(k,W); rec["witness"]=W[:r] if free(k,W[:r]) else W
    if r+1>N:
        rec["unsat"]="trivial (T>N)"; return rec
    f=cnf(k,N,r+1); base=f"/tmp/g2_{k}_{N}"
    f.to_file(base+".cnf")
    with Solver(name="glucose4",bootstrap_with=f.clauses,with_proof=True) as s:
        t=time.time(); ok=s.solve(); rec["unsat_s"]=round(time.time()-t,3)
        assert not ok, "found set larger than claimed r!"
        pr=s.get_proof()
    open(base+".drup","w").write("\n".join(pr)+"\n")
    rec["cnf_sha256"]=hashlib.sha256(open(base+".cnf","rb").read()).hexdigest()
    rec["proof_sha256"]=hashlib.sha256(open(base+".drup","rb").read()).hexdigest()
    rec["proof_lines"]=len(pr)
    t=time.time()
    p=subprocess.run([DT,base+".cnf",base+".drup","-t","20000"],capture_output=True,text=True)
    rec["drat_trim_s"]=round(time.time()-t,2)
    rec["drat_trim"]="VERIFIED" if "s VERIFIED" in p.stdout else ("NOT VERIFIED: "+p.stdout[-300:])
    os.remove(base+".drup")
    return rec
if __name__=="__main__":
    k,a,b=map(int,sys.argv[1:4]); fn={3:"bA003002.txt",4:"bA003003.txt",5:"bA003004.txt",6:"bA003005.txt"}[k]
    R={int(x.split()[0]):int(x.split()[1]) for x in open(fn) if len(x.split())==2}
    outf=f"g2_k{k}.jsonl"
    for N in range(a,b+1):
        rec=run(k,N,R[N]); print(json.dumps({x:rec[x] for x in rec if x!="witness"}),flush=True)
        open(outf,"a").write(json.dumps(rec)+"\n")
