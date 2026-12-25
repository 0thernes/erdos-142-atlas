from pathlib import Path
import json, hashlib, sys
D=10**6; L=346271
p=Path(__file__).resolve().with_name('polynomial-coefficients.json')
rows=json.loads(p.read_text(encoding='utf8'))
eval_poly=lambda cs,u: sum(c*u**(len(cs)-i-1) for i,c in enumerate(cs))
checks=0
for row in rows:
 r,shift=row['r'],row['shift']
 assert all(c>0 for c in row['lower']+row['upper'])
 assert len(row['lower'])<=9 and len(row['upper'])<=9
 for u in list(range(9))+[10,31,101,10**6]:
  q=4*(u+shift)+r;n=4*q+1;T=n*q*(q*q+q//4)
  lower=D**8*T*n**4-4*(2*D*q+L)**8-3*D**8*n**4
  upper=4*(16*q+3)**8-8**8*T*n**4
  assert lower==eval_poly(row['lower'],u)>0
  assert upper==eval_poly(row['upper'],u)>0
  checks+=2
for q in range(4,100004):
 n=4*q+1;M=n*q*(q*q+q//4)//4;C=M*n**4
 assert (2*D*q+L)**8<D**8*C
 assert 8**8*C<(16*q+3)**8
q=7;n=4*q+1;M=n*q*(q*q+q//4)//4;C=M*n**4
assert D**8*C<(2*D*q+L+1)**8
assert (2*D*q+L)**8<D**8*C
source=Path(sys.argv[1])
raw=source.read_bytes();sha=hashlib.sha256(raw).hexdigest();gitblob=hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()
assert sha=='8060fc7be1de0e1283ae5699d5cb8980ac849c917e99f63e1b3d57f4871113f9'
assert gitblob=='3c96d9797532215451081b343f0d8f3617b27303'
result={'polynomial_identity_checks':checks,'certificate_degree_bound':8,'residues':[0,1,2,3],'exact_q_tests':100000,'negative_control':{'q':q,'n':n,'M':M,'C':C,'scaled_gap_to_next':str((2*D*q+L+1)**8-D**8*C)},'source_sha256':sha,'source_gitblob':gitblob,'scope':'Two universal inequalities bound the existing witness root only. The lower bound transfers to Shannon capacity; the upper bound is not a capacity upper bound. The next millionth fails at q=7 only for this family.'}
print(json.dumps(result,indent=2))
