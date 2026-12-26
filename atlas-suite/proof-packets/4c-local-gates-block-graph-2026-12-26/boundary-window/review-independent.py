from itertools import product,combinations
from pathlib import Path
import json
def no_potential(A,Q,M):
    # Independently compute all *feasible ordered* triples of A and signed d.
    A=set(A); adj={x:set() for x in A}
    for x,y in combinations(A,2):
        if (x-y)%Q in (1,Q-1,Q//2):adj[x].add(y);adj[y].add(x)
    comp={}
    for x in A:
        if x in comp:continue
        stack=[x];comp[x]=x
        while stack:
            for y in adj[stack.pop()]:
                if y not in comp:comp[y]=x;stack.append(y)
    V=set(comp.values()); edges={a:set() for a in V};strict=[]
    for x,y,z in product(A,repeat=3):
        r=x+z-2*y
        d=-(r%Q)
        if d not in (-1,0,1):
            d+=Q
        if abs(d)>1 or abs((r+d)//Q)>1:continue
        local=x%M+z%M-2*(y%M)+d
        assert local%M==0 and abs(local//M)<=1
        c=bool(local); X,Y,Z=comp[x],comp[y],comp[z]
        if X==Y==Z and c:return 1
        if X==Z:a=X
        elif X==Y:a=Z
        elif Z==Y:a=X
        else:continue
        edges[a].add(Y)
        if c:strict.append((a,Y))
    for a,y in strict:
        seen={y};stack=[y]
        while stack:
            if a in seen:return 2
            for b in edges[stack.pop()]:
                if b not in seen:seen.add(b);stack.append(b)
    return 0
expected={(r['w'],r['r']):r['counts_unknown_sameCC_strictcycle'] for r in map(json.loads,Path('exact-results.jsonl').read_text().splitlines())}
results=[]
for w in (2,3,4):
    Q=1<<w
    for r in range(1,w):
        cnt=[0,0,0];M=1<<r
        for A in combinations(range(Q),Q//2+1):cnt[no_potential(A,Q,M)]+=1
        # Different iteration order may assign both contradiction types, only complete exclusion required.
        assert cnt[0]==0 and sum(cnt)==sum(expected[w,r])
        results.append([w,r,cnt])
# Check explicit half-density feasible masks for all widths up to 7 and all marks.
masks=0
for w in range(2,8):
 Q=1<<w
 for r in range(1,w):
    M=1<<r;A={x for x in range(Q) if x&M==0}
    assert len(A)==Q//2
    for x,y,z in product(A,repeat=3):
        R=x+z-2*y;d=-(R%Q)
        if d not in (-1,0,1):d+=Q
        if abs(d)>1 or abs((R+d)//Q)>1:continue
        assert (x%M+z%M-2*(y%M)+d)==0
    masks+=1
print(json.dumps(dict(results=results,all_dense_masks=sum(sum(r[2]) for r in results),half_density_masks=masks,status='PASS')))
