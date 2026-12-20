"""Re-evaluate the two local interpolation columns and Lewis section 6 from equations.
Rational arithmetic only. Enumerate the planar arrangement, including the tail term.
"""
from fractions import Fraction as F
from itertools import combinations
import json

def require(ok):
    if not ok:
        raise ValueError("certificate rejected")
def pos(x):
    return max(0,x)
def row(q):
    return [str(q),float(q)]

def polygon(A,B0,nu,sigma,knots,low,t,margin,tail=False):
    # Lines a*B+b*g=c. In the mixed case also split at B-g=P.
    P=3*A/2
    lines=[(1,0,B0),(0,1,F(0)),(-sigma,1,nu-sigma*B0),(F(2,3),-1,A)]
    lines+=[(1,0,k) for k in knots]
    if tail: lines.append((1,-1,P))
    vertices=set()
    for (a,b,c),(d,e,f) in combinations(lines,2):
        det=a*e-b*d
        if not det: continue
        x,y=(c*e-f*b)/det,(a*f-d*c)/det
        if x>=B0 and 0<=y<=nu+sigma*(x-B0):
            vertices.add((x,y))
    val,x,y=min((low(x,y)-2*t,x,y) for x,y in vertices)
    require(val>margin and 0<sigma<F(2,3))
    # To the right of every crossing with the upper and lower edges,
    # all pieces use the same branches, so only the two extreme rays remain.
    X=max(x for x,y in vertices)+1
    require(X>max(knots) and F(2,3)*X-A>nu+sigma*(X-B0) and X-P>nu+sigma*(X-B0))
    slopes=[low(X+1,v)-low(X,0) for v in (0,sigma)]
    require(min(slopes)>0)
    return dict(vertices=len(vertices),minimum=row(val),point=[str(x),str(y)],rays=list(map(row,slopes)))

def local(second):
    data=("1.712817 .5743662 1.00000001 .14359151 .14359152 .50000005 2.4256338 .68050 2.99215 .074228 .710831 .64360 .999999 .00000007" if second else
          "1.712825 .574351 1.0000001 .1435876 .143588 .500001 2.425649 .68045 2.993 .07408 .710715 .644 .9999 .0000002")
    A,s,t,n,nu,sigma,B0,r,b,w,K,x2,l2,margin=map(F,data.split())
    P=3*A/2
    rho=(A+s)/s if second else F(4)
    l=2*s/P
    ch=1-1/(2*rho)
    ct=1/(rho+1)
    theta=l*l/((ch/ct+l)*(2-l))
    a=l-(2-l)*theta
    x1=(1-w)*s/(K-w*s/x2)
    u=2*s/b
    z=l2*s/x2
    L=2*(1-K)+(1-w)*u+w*z
    G=3*(1-K)+2*w*z
    require(3<rho<=4 and A+s<=rho*s and 1/rho<l<(1+1/rho)/2)
    require(s<x2<x1<1-n and 2*x2-l2*t>2*n and 0<G<L<1 and L+K>1)
    require(2*x1<b and s+n<1 and (A+s)/2+n<F(3,2)<A and A+s>2+n)
    require(2*(1-l)*(1+theta)>1 and 2<B0<2*A-t and n<nu<(B0-t)/2)
    def low(B,g):
        D=pos(3*A+3*g-2*B)
        R=s+g+pos(l*B-2*s)
        one=B-R+theta*(B/3-R)+a*D
        two=B-s-K*g-(1-w)*pos(u*B-2*s)+(L+K-1)*D
        return r*one+(1-r)*two
    out=polygon(A,B0,nu,sigma,[P,b],low,t,margin)
    H=A+s/2
    high=min(H,r*(H+1))-2*t
    require(high>margin and A+s>2)
    out.update(high=row(high),rho=row(rho),threshold=row(1/(2+A)))
    return out

def lewis(new=False):
    A,s,t,B0,nu,sigma,lm,w,u,x2,l2,l,us,rho,m,c,j,k=map(F,
        "1.7125 .57509 1.0000001 2.4249998 .1437502 .5000001 .42814 .188 .17935 .64376 .999999 .29778 .1865 .10799 .36370 .56086 .06073 .01471".split())
    if new:
        A,s,t,B0,nu,sigma,lm,w,u,x2,l2,l,us,rho,m,c,j,k=map(F,
            "1.712484 .575096 1.00000001 2.42496798 .14375802 .50000001 .428282 .188422 .179258 .643758115 .9999999 .297781 .186669 .108001 .363762 .560823 .060712 .014703".split())
    require(m+c+j+k==1)
    P=3*A/2
    lc=2*s/P
    order=(A+s)/s if new else F(4)
    require(3<order<=4 and 1/order<lc<(1+1/order)/2)
    ratio=order+F(1,2)-1/(2*order)
    tc=lc**2/((ratio+lc)*(2-lc))
    ac=lc-(2-lc)*tc
    L=2*u+(1-w)*lm+w*l2*s/x2
    am=L-u
    Ls=l+2*us
    theta=rho/(1-rho)
    aw=(Ls-us-4*rho/3)/(1-rho)
    H=A+s/2
    hp=A+A/6
    def low(B,g):
        D=pos(3*A+3*g-2*B)
        C=s+g+pos(lc*B-2*s)
        W=s+(1-us)*g+pos(l*B-2*s)
        return (m*(B-s-(1-u)*g-(1-w)*pos(lm*B-2*s)+am*D)
                +c*(B-C+tc*(B/3-C)+ac*D)
                +j*(B-W+theta*(B/3-W)+aw*D)
                +k*min(hp,B-A/3-g))
    margin=F(1,2000000 if new else 100000)
    out=polygon(A,B0,nu,sigma,[P,2*s/lm,2*s/l],low,t,margin,True)
    y=m*(1-L)-j*Ls/(1-rho)
    f=k/3-2*j*theta/3
    flag=F("2.287579" if new else "2.2875")
    require(t+3*hp<3*(H+s/(2*rho))/2 and flag<A+s)
    require(m*L+c*ac+j*aw-k/2>0 and min(y,f)>0)
    require(c*(1+tc)*(1-lc)*flag-m*H>0)
    high=(1-k)*H+k*hp-2*t
    require(high>margin)
    if new:
        require(high==F(301899,500000000000))
        n=F(".14375801")
        x1=(1-w)*s/(1-u-w*s/x2)
        xs=s/(1-us)
        require(all(s<x<1-n for x in (x1,x2,xs)) and 2*x2-l2*t>2*n)
        require(lm*x1<s and l*xs<s and rho+(1-rho)/300<F(1,9)<Ls-3*us)
        require(0<3*u+2*w*l2*s/x2<L<1)
        for v in (s,A/3):
            xi=A+v-8*F("1e-12")
            require((A+v)/2+n<F(3,2)<A and v/2>n and v+n<1 and xi>F("2.14"))
            require(xi-(xi-v/2)/F("1.99")>(xi-v/2)/2+n)
    out.update(high=row(high),y=row(y),f=row(f),threshold=row(1/(2+A)))
    return out

if __name__=="__main__":
    results=dict(fixed=local(False),variable=local(True),mixed=lewis())
    seq=[F(1,6),F(3,17),F(2,11),F(1,5),F(1,4),F(20000,74257)]
    seq += [F(v["threshold"][0]) for v in results.values()]+[F(27,100)]
    require(all(a<b for a,b in zip(seq,seq[1:])))
    results["difference"]=str(seq[-2]-seq[-3])
    results["mixed_variable"]=lewis(True)
    threshold=F(results["mixed_variable"]["threshold"][0])
    require(seq[-2]<threshold==F(250000,928121)<F(10000,37109)<F(83,308)<F(27,100))
    A,s,t,k=map(F,"1.7037 .5615293 1.00000001 .01305722".split())
    fail=(1-k)*(A+s/2)+k*7*A/6-2*t
    require(fail==F("-.015493778184273"))
    results["countertest"]=row(fail)
    results["lead_over_local"]=row(F(10000,37109)-threshold)
    print(json.dumps(results,indent=2))
