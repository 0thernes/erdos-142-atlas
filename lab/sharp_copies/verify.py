"""Exact finite checks for the copy bound. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import product
from math import comb


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def forms():
    # A Bernoulli block with arbitrary signs, plus slack on the centered line.
    count = 0
    for p in [F(x, 8) for x in range(9)]:
        for x, y, z in product(range(-2, 3), repeat=3):
            a = F(x*x)
            b = p*(1-p)*y*y+z*z
            T = p*(1-p)*x*y
            C = p*(1-p)**2*y*y + p*z*z
            u = F(5, 3)-F(5, 8)*p
            q = 1-p+u
            left = p*a*(1-p)**2 + 2*T*(1-p)*q + C*q*q
            right = (1-p)*a*p*p + 2*T*p*q + (b-C)*q*q
            total = p*a+2*T+C
            check(min(left, right) >= 0, 'nonnegative squares')
            check((1+u)*left+u*right == q*(q*(total+u*b)-p*u*a), 'identity')
            check(total >= F(5, 8)*p*(a+b)-F(5, 3)*b, 'bound')
            count += 1
    print('rational block tests', count)


def jacobi(B, p, j):
    return ((B-j)*p+j*(1-p), (B-j)*(j+1)*p*(1-p))


def verify_matrix():
    # Directly sum against the binomial masses. The elementary symmetric
    # products in the centered bits implement each homogeneous layer.
    entries = 0
    for B in range(2, 11):
        for p in (F(1, 7), F(1, 2), F(5, 7)):
            def basis(j, x):
                return sum(comb(x, l)*comb(B-x, j-l)*(1-p)**l*(-p)**(j-l)
                           for l in range(j+1))
            vs = [[basis(j, x) for x in range(B+1)] for j in range(B+1)]
            prob = [comb(B,x)*p**x*(1-p)**(B-x) for x in range(B+1)]
            norm = [comb(B,j)*(p*(1-p))**j for j in range(B+1)]
            for j in range(B+1):
                D, H2 = jacobi(B,p,j)
                for k in range(j, B+1):
                    products = [z*a*b for z,a,b in zip(prob,vs[j],vs[k])]
                    check(sum(products) == (norm[j] if j == k else 0), 'Gram')
                    m = sum(x*value for x,value in enumerate(products))
                    if k == j:
                        check(m == D*norm[j], 'diagonal')
                    elif k == j+1:
                        check(m > 0 and m*m == H2*norm[k]*norm[j], 'coupling')
                    else:
                        check(m == 0, 'outside band')
                    entries += 1
    print('direct binomial matrix entries', entries)


def window(c, r, k, t):
    B, p, d, m = r*r, c/r, 2*r-1, int(c*r/4)
    check(0 < p < 1 and 1 < k <= d+1 and d < B and m >= 2*r and t>0, 'input')
    diagonals = 0
    for j in range(d-k+1,d+1):
        a, h2 = jacobi(B,p,j)
        diagonals += a
        if j < d:
            check(h2 >= (t*r)**2, 'coupling too small')
    bound = (diagonals-2*(k-1)*t*r)/k
    check(bound < m+2*r, 'no violation')
    print('c',c,'r',r,'k',k,'m',m,'upper quotient',bound,'target',m+2*r)


def main():
    forms()
    verify_matrix()
    window(F(12),10000,100,F(19,4))
    window(F(14),1000000,1000,F(527,100))
    window(F(14221,1000),10**10,100000,F(5333,1000))
    try:
        window(F(15),10000,100,F(11,2))
    except ArithmeticError as e:
        check(str(e)=='coupling too small', 'wrong rejection')
        print('overstated coupling rejected')
    else:
        raise ArithmeticError('invalid certificate accepted')


if __name__ == '__main__':
    main()
