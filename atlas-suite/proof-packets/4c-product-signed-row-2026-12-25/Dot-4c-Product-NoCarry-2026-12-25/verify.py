import itertools as I, math, json
from pathlib import Path
count=0; examples=0; fibers=0
for B in range(2,12):
    large=[]
    for mask in range(1,1<<B):
        A=[i for i in range(B) if mask>>i&1]
        if len(A)<= (B+1)//2: continue
        S=next(((x,y,z) for x,y,z in I.product(A,repeat=3) if x+z-2*y==B),None)
        R=next(((x,y,z) for x,y,z in I.product(A,repeat=3) if x+z-2*y==-1),None)
        assert S and R and any(v+1 in A for v in A)
        large.append((A,S,R)); count+=1
    if B<=7:
        for (A,S,_),(D,_,R) in I.product(large,repeat=2):
            a,b,c=[S[j]+B*R[j] for j in range(3)]
            P={x+B*y for x in A for y in D}
            assert a in P and b in P and c in P and a+c==2*b and a!=c
            assert (a%B+c%B-2*(b%B))==B
            examples+=1
for B in range(2,8):
    hist={}
    for v in I.product(range(B),repeat=4):
        s=sum(x*x for x in v); hist[s]=hist.get(s,0)+1
    for s,n in hist.items():
        r=1 if s==0 else 8*sum(k for k in range(1,s+1) if s%k==0 and k%4)
        assert n<=r<=32*B*B*(1+math.log(4*B*B))
        fibers+=1
    # concrete product with no carry: all digits in lower half, so no local B transfer.
    A=list(range((B+1)//2)); d=5
    hist={}
    for v in I.product(A,repeat=d):
        s=sum(x*x for x in v); hist[s]=hist.get(s,0)+1
    C=32*B*B*(1+math.log(4*B*B)); L0=d*math.log(B/len(A))
    for n in hist.values():
        assert n<=len(A)**(d-4)*C
        assert math.log(B**d/n)+1e-12>=(1-4/d)*L0+2*math.log(B)-math.log(32*(1+math.log(4*B*B)))
        fibers+=1
tail=0
for q in range(2,6):
  for d in range(2,7):
    for C in range(1,3):
      words=[v for v in I.product(range(q+1),repeat=d) if d*q*q-sum(x*x for x in v)<=C*q*q]
      assert all(sum(q-x for x in v)<=C*q for v in words)
      assert len(words)<=math.comb(C*q+d,d)
      tail+=len(words)
out=dict(status='PASS',large_alphabets=count,encoded_pair_APs=examples,four_square_and_shell_controls=fibers,high_tail_words_checked=tail)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
