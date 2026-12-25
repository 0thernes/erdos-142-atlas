import itertools,random,json,hashlib,math,time
from pathlib import Path
rng=random.Random(14203)
def cap(m): return 2*(m//4)+min(m%4,2)
def preserved(points,a,d):
    x,y,z,w=(points[a+k*d] for k in range(4))
    return all((b-a)%5==(c-b)%5==(e-c)%5 for a,b,c,e in zip(x,y,z,w))
def axis(n):
    return [tuple(min(4,max(0,i-4*j)) for j in range((n+2)//4)) for i in range(n)]
def check(points):
    n=len(points)
    assert len(set(points))==n
    total_loss=0; steps=0; windows=0
    for d in range(1,(n-1)//3+1):
        g=[preserved(points,a,d) for a in range(n-3*d)]
        windows+=len(g)
        for r in range(d):
            chain=g[r::d]
            assert sum(chain)<=cap(len(chain))
        loss=len(g)-sum(g)
        assert n<=2*loss+5*d
        q,r=divmod(len(g),d)
        assert loss >= r*(q+1-cap(q+1))+(d-r)*(q-cap(q))
        if d<=n//5: total_loss+=loss
        steps+=1
    D=n//5
    assert 2*D*n<=4*total_loss+5*D*(D+1)
    return steps,windows
scalar=0; admissible=0
for a,b,c,d,e,f in itertools.product(range(5),repeat=6):
    scalar+=1
    if all((x-2*y+z)%5==0 for x,y,z in [(a,b,c),(b,c,d),(c,d,e),(d,e,f)]):
        admissible+=1; assert a==f
axes=0; randoms=0; steps=0; windows=0
for n in range(1,121):
    pts=axis(n)
    s,w=check(pts);steps+=s;windows+=w
    assert sum(preserved(pts,i,1) for i in range(max(0,n-3)))==cap(max(0,n-3))
    axes+=1
for n in range(1,6):
    for perm in itertools.permutations(range(5),n):
        s,w=check([(x,) for x in perm]);steps+=s;windows+=w;randoms+=1
for dim in (2,3,4):
    population=list(itertools.product(range(5),repeat=dim))
    for _ in range(250):
        n=rng.randint(1,min(65,len(population)))
        s,w=check(rng.sample(population,n));steps+=s;windows+=w;randoms+=1
# Negative controls: noninjective finite field walk preserves all consecutive starts.
bad=[(i%5,) for i in range(20)]
assert len(set(bad)) < len(bad)
assert sum(preserved(bad,i,1) for i in range(17)) > cap(17)
# Incorrect cap ceil(m/2) fails at m=2, axis path.
assert sum(preserved(axis(5),i,1) for i in range(2))==2>math.ceil(2/2)
# Dropping one second difference allows endpoint inequality; verify all four conditions individually necessary.
controls=2
for k in range(4):
    found=False
    for v in itertools.product(range(5),repeat=6):
        checks=[(v[i+2]-2*v[i+1]+v[i])%5==0 for i in range(4)]
        if v[0]!=v[5] and not checks[k] and all(checks[i] for i in range(4) if i!=k):
            found=True;break
    assert found
    controls+=1
# Calculate exact lower bound by residue length, compared with simple 30% asymptotic inequality.
aggregate=[]
for n in range(4,501):
    exact=sum((d-r)*(q-cap(q))+r*(q+1-cap(q+1)) for d in range(1,(n-1)//3+1) for q,r in [divmod(n-3*d,d)])
    alternate=sum(min(d,max(0,n-(t+2)*d)) for t in range(3,n-2) if t%4 in (0,3) for d in range(1,(n-1)//(t+2)+1))
    assert exact==alternate
for n in (100,1000,10000,100000):
    total=0; lower=0
    for d in range(1,(n-1)//3+1):
        m=n-3*d; q,r=divmod(m,d)
        lower+=(d-r)*(q-cap(q))+r*(q+1-cap(q+1))
        total+=m
    aggregate.append({'N':n,'total':total,'lower_exact_residue':lower,'fraction':lower/total})
out={'scalar_six_tuples':scalar,'scalar_admissible':admissible,'sharp_axis_lengths':axes,'permutation_and_random_embeddings':randoms,'fixed_step_tests':steps,'progression_windows':windows,'negative_controls':controls,'triangular_identity_checks':497,'aggregate_arithmetic':aggregate}
Path('replay.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
