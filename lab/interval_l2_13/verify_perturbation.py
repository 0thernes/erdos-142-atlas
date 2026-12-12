"""Extra arithmetic checks for the strict-density corollary."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from verify_affine_seventh import A, B, candidates, residual, require

eps = Q(1,384)
q = 6 - eps
m = q + 1
gamma = 2*q/3
p = 1/m


def features(row):
    w = m**(2-len(row))
    v = Counter({('mass', 0):w})
    for a in row:
        v['mid',a] += w*gamma/2
        v['end',a] += w*gamma
    if len(row)==2:
        a,b=row
        v['mid',Q(a+b,2)]-=1
        v['end',2*a-b]-=1
        v['end',2*b-a]-=1
        v['gap',b-a]+=1
        v['gap',Q(b-a,2)]+=1
        v['mix',2*a+b]+=1
        v['mix',a+2*b]+=1
    return v


def gram(e,f):
    u,v=features(e),features(f)
    return sum({'mass':gamma,'mid':2}.get(k[0],1)*u[k]*v[k] for k in u)


def main():
    counts=Counter()
    norm=0
    for x,t in candidates():
        e=(0,1)
        f=(x,x+t)
        sites=sorted(set(e+f))
        n=sum(a+c==2*b for a,b,c in combinations(sites,3))
        u=0 if n else gamma*m**(4-len(sites))
        if not n and len(sites)==4:
            u+=sum(w*(sum(i*s for i,s in zip(form,sites))==0)
                   for forms,w in [(A,2),(B,1)] for form in forms)
        change=u-gram(e,f)-residual(e,f)
        counts[len(sites),n]+=1
        expected={(2,0):gamma*q*q-144,(3,1):20-gamma*(q-1),(4,2):gamma-4}
        require(change==expected.get((len(sites),n),0),'perturbation mismatch')
        norm+=abs(change)
    require((counts[2,0],counts[3,1],counts[4,2])==(1,6,18),'support counts')
    require(norm<128*eps==Q(1,3),'row difference bound')
    require(p==Q(384,2687) and Q(1,7)<p<Q(1,6),'density')
    require(Q(60,17)-Q(5,4)>2,'square estimate')
    require(1-p-9*p*p/(1-p)-3*p*(1-p)/(2-3*p)>Q(23,90),'localizer')
    print(f'PASS density {p}, difference row sum {norm} < 1/3')
    print('PASS 1 diagonal, 6 AP overlaps, 18 double triples')


if __name__=='__main__':
    main()
