from itertools import combinations, product
from pathlib import Path
from hashlib import sha256
import json
P=Path(__file__).parent
fixture=P/"witness22.json"
assert sha256(fixture.read_bytes()).hexdigest()=="2581857c59ba0e57568a096ad438e2e33393766f48e143990f2dc8a53c41231e"
w=set(json.loads(fixture.read_text("utf-8-sig"))["fieldWitness22"])
assert sorted(w)==[0,1,2,3,9,10,11,12,14,16,17,18,21,26,28,29,32,33,44,45,46,48]
dirs=[[frozenset(7*b+y for y in range(7)) for b in range(7)]]
dirs += [[frozenset(7*x+(s*x+b)%7 for x in range(7)) for b in range(7)] for s in range(7)]
lines=sum(dirs,[])
assert len(set(lines))==56
for d in dirs:assert len(set.union(*(set(l) for l in d)))==49 and sum(map(len,d))==49
for i,j in combinations(range(8),2):
 for l,h in product(dirs[i],dirs[j]):assert len(l&h)==1
for x in range(49):
 thru=[l for l in lines if x in l];assert len(thru)==8
 assert sorted(y for l in thru for y in l if y!=x)==[y for y in range(49) if y!=x]
E={tuple(sorted(p)) for l in lines for p in combinations(l,5)}
direct=set()
for x,y,u,v in product(range(7),repeat=4):
 if (u,v)!=(0,0):direct.add(tuple(sorted(7*((x+j*u)%7)+(y+j*v)%7 for j in range(5))))
assert E==direct and len(E)==1176
assert len(w)==22 and max(len(w&l) for l in lines)==4
assert not any(set(e)<=w for e in E)
opts=[(a,b,c) for a,b,c in product(range(57),repeat=3) if a+b+c<=56 and 2*a+3*b+4*c==184 and 4*a+3*b==46]
assert opts==[(1,14,35),(7,6,38)]
types=[(a,b,c,7-a-b-c) for a,b,c in product(range(8),repeat=3) if a+b+c<=7 and 2*a+3*b+4*c==23]
assert types==[(0,1,5,1),(0,5,2,0),(1,3,3,0),(2,1,4,0)]
fits=[]
for m in product(range(9),repeat=4):
 if sum(m)!=8:continue
 totals=[sum(m[i]*types[i][j] for i in range(4)) for j in range(4)]
 if tuple(totals[:3]) in opts:fits.append((m,totals))
assert fits==[((6,1,1,0),[1,14,35,6])]
# Six nonparallel empty lines contain at least 42-15=27 distinct points.
assert 6*7-6*5//2==27>49-23
out={"status":"PASS","value":22,"scope":"proper F7^2 5AP only; elementary analytic upper, independent exact finite checks","lines":len(lines),"five_AP_subsets":len(E),"witness22":sorted(w),"max_witness_line":4,"incidence_cases":opts,"direction_types":types,"only_direction_multiset":fits,"empty_line_union_lower":27,"complement_if_23":26}
(P/"result.json").write_text(json.dumps(out,indent=2)+"\n","utf8")
print(json.dumps(out))
