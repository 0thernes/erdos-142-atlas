"""Exact finite ATG-inspired labelled carry test; no external theorem imported."""
from itertools import product,combinations
from math import gcd
from functools import reduce
import json
B=10
S=(-1,0,1)
Dsafe=(0,2,7); Dbad=(0,2,5)

def transfer(D):
    M=[[0]*3 for _ in S]
    active=[]
    for x,y,z,c,cp in product(D,D,D,S,S):
        if x+z-2*y+c==B*cp:
            M[c+1][cp+1]+=1
            active.append((x,y,z,c,cp))
    return M,active

def det(a):
    return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0])

def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def smith3(a):
    d1=reduce(gcd,(abs(x) for row in a for x in row),0)
    d2=reduce(gcd,(abs(a[i][j]*a[k][l]-a[i][l]*a[k][j])
                  for i,k in combinations(range(3),2)
                  for j,l in combinations(range(3),2)),0)
    d3=abs(det(a))
    assert d1 and d2 and not d3 and d2%d1==0
    return (d1,d2//d1,0)

def labelled_rows(entries):
    # Flattening (x,c')|(y,z,c); no column can see two nonzero rows.
    rows={}
    for x,y,z,c,cp in entries:
        k=(y,z,c)
        assert k not in rows or rows[k]==(x,cp)
        rows[k]=(x,cp)
    return sorted(set(rows.values()))

def flagged_matrix(M,k):
    # State=(flag,carry): flag0 means all digits equal so far.
    # D0 has exactly k diagonal transitions 0 to 0.
    D0=[[0,0,0],[0,k,0],[0,0,0]]
    D1=[[a-b for a,b in zip(x,y)] for x,y in zip(M,D0)]
    assert min(x for row in D1 for x in row)>=0
    return [a+b for a,b in zip(D0,D1)]+[[0,0,0]+row for row in M]

def pow_entry(M,n,i,j):
    row=[int(k==i) for k in range(len(M))]
    for _ in range(n):row=[sum(x*y for x,y in zip(row,col)) for col in zip(*M)]
    return row[j]

def word_set(D,n):
    return {sum(d*B**i for i,d in enumerate(ds)) for ds in product(D,repeat=n)}

def ordered_AP(A):
    return sum((x+z)%2==0 and (x+z)//2 in A for x,z in product(A,repeat=2))

Ms,es=transfer(Dsafe);Mb,eb=transfer(Dbad)
assert Ms==[[0,0,0],[1,3,1],[0,0,2]]
assert Mb==[[0,2,0],[1,3,1],[0,0,0]]
Ps=[[0,1,0],[0,0,1],[1,0,0]]; Qs=[[1,-1,-3],[0,0,1],[0,1,0]]
Pb=[[0,1,0],[1,0,0],[0,0,1]]; Qb=[[1,-3,-1],[0,1,0],[0,0,1]]
for M,P,Q in [(Ms,Ps,Qs),(Mb,Pb,Qb)]:
    assert abs(det(P))==abs(det(Q))==1
    assert mul(mul(P,M),Q)==[[1,0,0],[0,2,0],[0,0,0]]
    assert smith3(M)==(1,2,0)
    assert sum(x*x for row in M for x in row)==15
rs=labelled_rows(es);rb=labelled_rows(eb)
assert len(es)==len(eb)==7 and len(rs)==6 and len(rb)==5
sflag=flagged_matrix(Ms,3);bflag=flagged_matrix(Mb,3)
counts=[]
for n in range(1,7):
    a=pow_entry(Ms,n,1,1);b=pow_entry(Mb,n,1,1)
    assert a==3**n==ordered_AP(word_set(Dsafe,n))
    assert b==ordered_AP(word_set(Dbad,n))
    assert pow_entry(sflag,n,1,4)==a-3**n
    assert pow_entry(bflag,n,1,4)==b-3**n
    counts.append([n,a,b,a-3**n,b-3**n])
    if n>=2:assert b>3**n
assert all(x in word_set(Dbad,2) for x in (0,25,50))
assert 0+50==2*25

# A two-place local syndrome with exact signed carry bound.
total=valid=mod5=mod7=both=0
for x,y,z,c,cp in product(range(10),range(10),range(10),S,S):
    r=x+z-2*y+c-10*cp
    assert -29<=r<=29
    total+=1
    valid+=r==0
    mod5+=r%5==0;mod7+=r%7==0
    both+=(r%5==0 and r%7==0)
    assert (r%5==0 and r%7==0)==(r==0)
assert mod5>valid and mod7>valid and both==valid
out={"safe_digits":Dsafe,"bad_digits":Dbad,"safe":Ms,"bad":Mb,
     "smith":(1,2,0),"Frobenius_squared":15,
     "labelled_rows_safe":rs,"labelled_rows_bad":rb,
     "AP_counts_n_total_safe_total_bad_nontrivial_safe_nontrivial_bad":counts,
     "syndrome":{"total":total,"exact":valid,"mod5_only":mod5,
                 "mod7_only":mod7,"both":both},
     "negative_controls":{"nominal_rank_only_fails":True,
                          "witness_bad_depth2":(0,25,50),
                          "single_prime_test_fails":True}}
print(json.dumps(out,indent=2))

