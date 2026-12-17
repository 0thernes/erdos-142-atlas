"""Recompute the finite portion of the December review with pinned input bytes."""
import argparse
import csv
import json
import os
from fractions import Fraction as F
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "d145b156e6e38ba3ff8643511d0bb1bb25742fce"

def require(test, evidence):
    if not test:
        raise ValueError(evidence)

def first(word,k,steps):
    n = len(word)
    return next((d for d in steps for a in range(n)
                 if all(word[(a+i*d)%n]=="1" for i in range(k))), None)

def witness(w,k,steps,beta):
    require(set(w) <= {"0","1"} and F(w.count("1"),len(w)) == beta, (w,beta))
    require(first(w,k,steps) is None,(w,k))

def residue(n,points):
    return "".join("1" if i in points else "0" for i in range(n))

def check(root):
    def source(path):
        return sp.check_output(["git","show",PIN+":"+path],cwd=root).decode("utf8")
    def data(path):
        return json.loads(source(path))
    out = {"input_tree":PIN}
    jobs = {}
    words = {}
    def add(k,d,beta,w):
        b = F(beta)
        witness(w,k,range(1,d+1),b)
        require(len(w)>d,(k,d))
        require(jobs.setdefault((k,d),b)==b,(k,d))
        words[k,d] = w
    for line in source("neon4-dossier/lab/results/beta_exact_rust.jsonl").splitlines():
        row = json.loads(line)
        add(row["k"],row["D"],row["density"],row["word"])
    for file in ("ladder","k_ladder"):
        for row in data("grok-dossier/beta_ladder/"+file+".json")["rows"]:
            add(row.get("k",3),row["D"],row["beta"],row["witness"])
    for key,row in data("mcode-lab/results/extended_cutoffs.json").items():
        k,d = (int(x.split("=")[1]) for x in key.split(","))
        add(k,d,row["density"],row["witness"])
    for k,n in [(3,38),(4,21),(5,6),(6,4)]:
        require(all((k,d) in jobs for d in range(1,n+1)),(k,n))
    # For a plateau, one upper endpoint at its first cutoff suffices.
    tests = [(k,d,b.numerator,b.denominator) for (k,d),b in sorted(jobs.items())
             if jobs.get((k,d-1))!=b]
    tests.extend([(5,7,16,25),(5,25,3,5)])
    with tempfile.TemporaryDirectory() as temp:
        def build(name):
            exe = Path(temp)/(name+(".exe" if os.name=="nt" else ""))
            flags = ["-static","-Wl,--stack,16777216"] if os.name=="nt" else []
            sp.run([os.environ.get("CXX","g++"),"-O3","-std=c++17",*flags,
                    str(HERE/(name+".cpp")),"-o",str(exe)],check=True)
            return exe
        raw = sp.check_output([build("prefix_upper")],text=True,
                              input="".join("%d %d %d %d\n"%r for r in tests))
        results = [list(map(int,r.split())) for r in raw.splitlines()]
        require([tuple(r[:4]) for r in results]==tests,"incomplete upper results")
        out["upper_k_D_p_q_visits_depth_max"] = results
        highs = {(r[0],r[1]):r[-1] for r in results}
        for key,score in [((3,19),104),((3,27),30),((4,12),278),((4,14),68),
                          ((5,7),96),((5,25),38)]:
            require(highs[key]==score,key)
        counts = sp.check_output([build("prefix_counts")],text=True)
    # These additional upper certificates have separate replay commands in REVIEW.md.
    for start,end,beta,w in [
        (39,51,"3/13",residue(52,[0,1,3,7,8,10,18,32,37,38,41,43])),
        (52,64,"14/65",residue(65,[0,1,7,8,17,18,21,22,31,32,38,39,51,53]))]:
        for d in range(start,end+1):
            add(3,d,beta,w)
    add(4,22,"16/39","110010110100101011001000001101100101001101100000100110101001011010011000000000")
    for d in range(23,27):
        add(4,d,"11/27","111011011100000101010000000")
    witness(residue(27,[1,2,5,7,9,10,11,14,15,17,18,21,22,24,25]),5,range(1,27),F(5,9))
    w = "1111011110111101111000000"
    witness(w,5,range(1,25),F(16,25))
    for d in range(13,65):
        w = words[3,d]
        witness(w,3,range(1,len(w)),jobs[3,d])
    out["cyclic_triples_periods_by_D_13_to_64"] = [len(words[3,d]) for d in range(13,65)]
    out["Q3_D1_to_32"] = [str(jobs[3,2*d]/jobs[3,d]) for d in range(1,33)]
    out["first_steps_at_four_term_cutoffs_11_12_13"] = [
        first(words[4,d],4,range(1,141)) for d in (11,12,13)]
    require(out["first_steps_at_four_term_cutoffs_11_12_13"]==[12,14,14],"steps")
    caps = data("mcode-lab/results/roth_caps_cache.json")
    require(set(map(int,caps))==set(range(3,61))|{177},"cap coverage")
    out["missing_caps"] = sorted(int(p) for p,v in caps.items() if v is None)
    require(out["missing_caps"]==[53,55,56,57,58,59,177],"nulls")
    fc = data("mcode-lab/results/frontier_classification.json")
    tab = data("mcode-lab/results/frontier.json")["parts"]["family_table_3_8"]
    require(len(tab)==len(fc["full_table"])==256,"step table")
    for key,row in tab.items():
        steps = [int(i) for i in key.split(",") if i]
        b = F(fc["full_table"][key])
        require(F(row["density"])==b,key)
        witness(row["witness"],3,steps,b)
    upgrades = fc["witness_upgrades"]
    require(len(upgrades)==3 and len(fc["maximal_above_4_9"])==19,"upgrade rows")
    for r in upgrades:
        for t in ["stored","optimal"]:
            witness(r[t+"_witness"],3,r["steps"],F(r[t+"_density"]))
        require(F(r["stored_density"]) < F(r["optimal_density"]),r)
    out["tested_family_witnesses"] = len(tab)
    out["improved_witness_pairs"] = len(upgrades)
    coeff = {}
    maximal = {}
    for r in counts.splitlines():
        n,k,a,b = map(int,r.split())
        if a:
            coeff[n,k] = a
        if b:
            maximal[n,k] = b
    rows = list(csv.DictReader(source("lab/tsotchke_fit/maximal_spectrum.tsv").splitlines(),delimiter="\t"))
    require(len(rows)==len(maximal) and maximal=={(int(r["n"]),int(r["size"])):int(r["maximal_sets"])
                                               for r in rows},"spectrum")
    out["maximal_rows"] = len(rows)
    vector = [1]
    for n in range(1,41):
        sizes = sorted(k for m,k in maximal if m==n)
        require(sizes==list(range(sizes[0],sizes[-1]+1)),n)
        require(sizes[-1]==max(k for m,k in coeff if m==n),n)
        vector.extend(coeff[n,k] for k in range(sizes[-1]+1))
    archive = source("erdos142-opus-computation/delta_d2rb/oeis/b334187.txt")
    recorded = [tuple(map(int,r.split())) for r in archive.splitlines() if r and not r.startswith("#")]
    require(list(enumerate(vector))==recorded[:len(vector)],"flattened coefficient counts")
    out["coefficient_matches"] = len(vector)
    table = data("papers/suite/data/lc_table.json")
    failures = []
    for n,r,a,b,c,_,tag,_ in table:
        require((tag=="FAIL")== (b*b<a*c),n)
        if b*b<a*c:
            failures.append(n)
    require(failures==[58,59,63,64,65,74,104],failures)
    out["top_triples_regraded"] = len(table)
    out["failures_in_supplied_table"] = failures
    # A six-bit suffix is sufficient for positive differences 1 and 3.
    dp = {0:0}
    for n in range(501):
        require(max(dp.values())==(4 if n==5 else (4*n+6)//7),n)
        new = {}
        for state,count in dp.items():
            for bit in (0,1):
                if bit and (state&3==3 or state&36==36):
                    continue
                after = (state*2+bit)%64
                new[after] = max(new.get(after,0),count+bit)
        dp = new
    out["sparse_1_3_through"] = 500
    for k in range(3,101):
        # At 2k-1 all step-one intervals meet at the middle site.
        # At 2k the disjoint first and last intervals require two holes.
        def feasible(n, holes):
            return all(any((i-a)%d==0 and a<=i<=a+(k-1)*d for i in holes)
                       for d in (1,2) for a in range(n-(k-1)*d))
        require([i for i in range(2*k-1) if feasible(2*k-1,[i])]==
                ([k-1] if k%2 else []),k)
        for n in (2*k-1,2*k):
            require(any(feasible(n,[i,i+1]) for i in range(k-2,k+1)),(k,n))
    out["boundary_k_to"] = 100
    # Exact integer convolution for the specified sphere slice only.
    layer = [1]
    for _ in range(11):
        extra = [0]*(len(layer)+169)
        for i,a in enumerate(layer):
            for j in range(14):
                extra[i+j*j] += a
        layer = extra
    require(max(layer)==9194279765 and 27**11==3**33 and max(layer)>2**33,"sphere")
    out["sphere_11_14"] = [27**11,layer.index(max(layer)),max(layer),2**33]
    cases = list(csv.DictReader(source("grok-dossier/lab/verified_sat/replay-2026-12-01/cases.tsv").splitlines(),delimiter="\t"))
    require(len(cases)==312 and {(int(r["k"]),int(r["N"])) for r in cases}==
            {(k,n) for k,end in [(3,77),(4,67),(5,102),(6,80)] for n in range(k,end+1)},"SAT cases")
    require(all(r["drat_trim"]=="VERIFIED" and r["cake_lpr"]=="s VERIFIED UNSAT" and
                int(r["lrat_bytes"])>0 for r in cases),"recorded SAT verdicts")
    out["sat_rows_read"] = len(cases)
    bounds = [r["id"] for r in csv.DictReader(source("BOUND_ZOO.csv").splitlines())]
    out["correction_rows"] = ["B014N","B032R","B035R","B037R","B038R","B039R","B040R"]
    require(all(bounds.count(key)==1 for key in out["correction_rows"]),"correction IDs")
    return out

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo",type=Path,default=HERE.parents[2])
    args = parser.parse_args()
    print(json.dumps(check(args.repo),indent=2))
