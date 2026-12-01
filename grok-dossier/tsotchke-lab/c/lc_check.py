# SPDX-License-Identifier: Apache-2.0
import re,sys
r3=[0]+[int(x) for x in open('r3_table.txt').read().split(':')[1].split()]
a={}
for l in open('b262347.txt'):
    p=l.split()
    if len(p)==2 and not l.startswith('#'): a[int(p[0])]=int(p[1])
data={}
for f in ['lc_scan.out','lc_a.out','lc_b.out']:
    for m in re.finditer(r'N=(\d+) c_(\d+)=(\d+)',open(f).read()):
        data.setdefault(int(m[1]),{})[int(m[2])]=int(m[3])
for N in sorted(data):
    c=data[N]; r=r3[N]
    ok_a = (c.get(r)==a.get(N)) if N in a else None
    lhs=c[r-1]**2; rhs=c[r]*c[r-2]
    print(N, 'r3=',r, 'c_r-2..c_r=',c[r-2],c[r-1],c[r], 'A262347_match=',ok_a, 'LC(r-1):', 'PASS' if lhs>=rhs else 'FAIL', 'ratio c_{r-1}^2/(c_r c_{r-2})=%.4f'%(lhs/rhs))
