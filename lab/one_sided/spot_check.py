"""Recompute the five strip minima reported for allowance 2, one node each.

The full scan establishes minimality. This smaller test checks their values
with direct rational trapezoids, bypassing the accelerated scan completely.
"""
from fractions import Fraction as F
from pathlib import Path
from struct import unpack_from
import sys


def sample(raw, i, j):
    return unpack_from('<Q',raw,8*(32769*j+i))[0]


def integral(raw, left, right, child):
    # Integrate a strip of bilinear elements via the trapezoid rule, exact on
    # each affine segment. Keep a common vertical weight for whole segments.
    if left == right:
        return F(0)
    j,y = divmod((child+F(5,4))*64,1)
    if j == 128:
        j,y = 127,F(1)
    assert 0 <= j < 128 and 0 <= y <= 1
    L,R = (left+F(3,8))*32768, (right+F(3,8))*32768
    assert 0 <= L < R <= 32768
    def value(i):
        return (1-y)*sample(raw,i,j) + y*sample(raw,i,j+1)
    def edge(x):
        i,r = divmod(x,1)
        if r == 0:
            return value(i)
        return (1-r)*value(i)+r*value(i+1)
    start, stop = -(-L//1), R//1
    if stop < start:
        return (R-L)*(edge(R)+edge(L))/65536
    total = (start-L)*(edge(L)+value(start))+(R-stop)*(edge(R)+value(stop))
    if stop > start:
        for row,weight in ((j,1-y),(j+1,y)):
            total += weight*(sample(raw,start,row)+sample(raw,stop,row)+
                             2*sum(sample(raw,l,row) for l in range(start+1,stop)))
    return total/65536


def direct(raw,i,j):
    s,t = F(i,32768)-F(3,8), F(j,64)-F(5,4)
    a,k = F('0.673114'),F(4679,16384)
    g,e,h = a*(1/(2*k)-2),F('-0.001711'),F('0.001723')
    c,d = F('0.000916'),F('-0.000026')
    if s <= F(1,4):
        v = g*s+e*t
    elif s <= k:
        v = g*s+e*t+2*a*(s-F(1,4))
    elif s <= k+F(1,256):
        v = e*t+256*(s-k)*(h*t+c*(k+F(1,256))+d)
    else:
        v = (e+h)*t+c*s+d
    A,D = v-a/3, 2*a/3-2*v
    B,E = A+2*a*(F(1,2)+min(0,s)), D-4*a*min(F(1,4),max(0,s))
    return integral(raw,A,B,s)/(2*a) + integral(raw,E,D,-2*s)/(4*a)


def main(path):
    raw = Path(path).read_bytes()
    for i,j,target in [(17,104,5805096498113332), (14905,127,5805096565638742),
                       (20482,118,5805096571099721), (21689,113,5805096575995889),
                       (22243,51,5805096575927321)]:
        tf = direct(raw,i,j)
        answer = (tf-2)/sample(raw,i,j)
        if 10**16*answer//1 != target:
            raise ArithmeticError((i,j,answer,target))
        if (i,j)==(17,104) and tf!=F(21126102580755854613971404631519403,30904706452001128448000000):
            raise ArithmeticError(tf)
        print('PASS',i,j,'Tf',tf)


if __name__ == '__main__':
    main(sys.argv[1])
