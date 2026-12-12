"""Finite controls for PeriodTransfer.lean. Standard library only."""
from functools import cache
from fractions import Fraction
from itertools import product


def test(w,k,d):
    return all(any(not w[(a+i*d)%len(w)] for i in range(k)) for a in range(len(w)))


@cache
def masks(k,t,cyclic):
    return {sum(1<<((a+i*d)%t) for i in range(k)) if not cyclic else
            sum(1<<j for j in {(a+i*d)%t for i in range(k)})
            for a in range(t) for d in range(1,t)
            if cyclic or a+(k-1)*d<t}


@cache
def cap(k,t,cyclic=False):
    hs=masks(k,t,cyclic)
    return max(b.bit_count() for b in range(1<<t) if not any(b&h==h for h in hs))


def check():
    lengths=pairs=rigid=two=0
    for k in (3,4,5):
        q=k//2
        density = [Fraction(0)]*5
        for T in range(1,11):
            for w in product((0,1),repeat=T):
                M=sum(w)
                for D in range(1,5):
                    if not test(w,k,D):
                        break
                    density[D]=max(density[D],Fraction(M,T))
                    L=(k-1)*D+1
                    slack=[0]+[T*cap(k,t)-t*M for t in range(1,L+1)]
                    for t in range(1,L+1):
                        if slack[t]==0:
                            assert all(w[i]==w[(i+t)%T] for i in range(T))
                            rigid+=1
                        for u in range(t+1,min(t+D,L)+1):
                            assert (k-1)*(slack[t]+slack[u])>=M
                            pairs+=1
                        if t<=2*D+1:
                            assert T*cap(k,t,True)>=t*(M-q*slack[t])
                            lengths+=1
        for D in range(1,5):
            t=2*D+1
            a=cap(k,t)-t*density[D]
            for E in range(D+1,min(2*D,4)+1):
                u=2*E+1
                b=cap(k,u)-u*density[E]
                # Every cyclic t-competitor is in the short-period search.
                assert t<=10 and (k-1)*((1+q*t)*a+b)>=density[E]
                two+=1
    assert cap(3,5)==4 and cap(3,3,True)==2 and cap(3,2,True)==1
    print(f"Window lengths {lengths}, pairs {pairs}, equalities {rigid}, scale pairs {two}")
    print("Exhausted all binary words of periods 1..10 for k=3,4,5 and D=1..4.")
    print("Scale-pair checks use finite-period maxima only.")


if __name__=='__main__':
    check()
