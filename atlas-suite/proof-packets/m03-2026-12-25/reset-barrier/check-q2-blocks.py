import re,json
from pathlib import Path
from fractions import Fraction
data=Path("oeis-witness-candidate.txt").read_text(encoding="utf-8")
rows={1:[1],2:[1,2],3:[1,2,3],4:[1,2,3]}
for n,k,vals in re.findall(r'a\((\d+)\)=(\d+) from \{([^}]*)\}',data):
    n,k=int(n),int(k); w=list(map(int,vals.split(","))); assert len(w)==k; rows[n]=w
assert set(rows)==set(range(1,124))
for n in range(124,156):rows[n]=rows[123]
checks=0
for n,w in sorted(rows.items()):
    a=set(w);assert len(a)==len(w) and all(1<=x<=n for x in a)
    assert 3*len(a)>n,(n,len(a))
    for d in range(1,(n-1)//3+1):
        for x in range(1,n-3*d+1):
            assert not all(x+j*d in a for j in range(4)),(n,x,d)
            checks+=1
out={"covered_m":[1,155],"all_inequalities":"3*r4(m)>m", "exact_AP_checks":checks,
     "source":"https://oeis.org/A003003/a003003.txt",
     "source_rows":119,"padding":32,
     "conclusion":"No block cap b with 3*b<=m can be valid for any 1<=m<=155.",
     "not_claimed":"No exact upper bounds or priority; verified lower witnesses only."}
Path("q2-small-block-obstruction.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
