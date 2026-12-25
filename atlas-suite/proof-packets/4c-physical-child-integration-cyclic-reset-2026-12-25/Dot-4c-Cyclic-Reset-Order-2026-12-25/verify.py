from collections import Counter
import json

def val(B,W):return sum(x*B**i for i,x in enumerate(W))
def blocks(B,w):
    R=[];s=0
    for d in w:
        assert 0<=d<B
        if d%2:
            if s:R.append((prev,d));s=0
            else:prev=d;s=1
        else:
            assert s==0 and B<4*d<3*B
            R.append((d,))
    assert s==0;return tuple(R)

def rotations(W):return {W[i:]+W[:i] for i in range(len(W))}
def cyclic_kgrams(W,k):
    n=len(W)
    return Counter(tuple(W[(i+j)%n] for j in range(k)) for i in range(n))
def linear_kgrams(W,k):
    return Counter(W[i:i+k] for i in range(len(W)-k+1))

def main():
    n=0;reps=0;kgrams=0;linear_controls=0
    for m in list(range(1,1001))+[10**6,10**12]:
        B=24*m+4;Q=B*B;R=(Q-1)//3
        A=(16*m+3,14*m+3);V=(8*m+2,6*m+2);W=(1,22*m+5)
        a,v,w=(val(B,z) for z in (A,V,W))
        assert 3*R==Q-1 and v==a-R and w==a+R+1
        U=(A+V+W,V+W+A,W+A+V)
        assert val(B,U[0])+val(B,U[2])==2*val(B,U[1]) and U[0]!=U[2]
        n+=1
        for r in (1,2,3,7):
            X,Y,Z=(z*r for z in U)
            assert val(B,X)+val(B,Z)==2*val(B,Y) and X!=Z
            c=0;proper=False
            for x,y,z in zip(X,Y,Z):
                d=x+z-2*y+c
                assert d%B==0
                c=d//B;assert abs(c)<=1;proper|=c!=0
            assert c==0 and proper
            P=[blocks(B,z) for z in (X,Y,Z)]
            assert P[1] in rotations(P[0]) and P[2] in rotations(P[0])
            for k in (1,2,3,4,5,9):
                assert cyclic_kgrams(P[0],k)==cyclic_kgrams(P[1],k)==cyclic_kgrams(P[2],k)
                kgrams+=1
            assert not(linear_kgrams(P[0],2)==linear_kgrams(P[1],2)==linear_kgrams(P[2],2))
            linear_controls+=1;reps+=1
    print(json.dumps(dict(parametric_instances=n,repeated_integer_APs=reps,
          cyclic_kgram_controls=kgrams,linear_scope_negative_controls=linear_controls),indent=2))

if __name__=='__main__':main()
