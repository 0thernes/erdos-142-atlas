from pathlib import Path
import json, gzip, copy, math
# Load only the independent verifier definitions, not certificate runner.
source=Path('check_refutations.py').read_text(encoding='utf-8-sig').split('\nresults=[];',1)[0]
exec(compile(source,'check_refutations.py','exec'))
q14=json.load(gzip.open('proof-n14.json.gz','rt',encoding='utf8'));q15=json.load(gzip.open('proof-n15.json.gz','rt',encoding='utf8'));tests=[]
def test(label,q,alter):
 q=copy.deepcopy(q);alter(q)
 try:verify(q)
 except ValueError as e:tests.append({'label':label,'rejected':True,'reason':str(e)});print(label,'rejected:',e,flush=True)
 else:raise RuntimeError(label+' not rejected')
test('wrong root state',q14,lambda q:q.__setitem__('root',0))
test('corrupt root budget',q14,lambda q:q['nodes'][q['root']].__setitem__(1,0))
test('missing branch child',q14,lambda q:next(x[2][2] for x in q['nodes'] if x[2][0]=='branch').pop())
test('reused wrong branch child',q14,lambda q:(lambda cs:cs.__setitem__(0, cs[-1]))(next(x[2][2] for x in q['nodes'] if x[2][0]=='branch' and x[2][2][0]!=x[2][2][-1])))
test('pack repeated edge',q15,lambda q:q['nodes'][0][2][1].__setitem__(1,q['nodes'][0][2][1][0]))
test('zero-budget false',q14,lambda q:next(x for x in q['nodes'] if x[2][0]=='zero').__setitem__(1,1))
test('witness same size but contains AP',q14,lambda q:q.__setitem__('witness',list(range(8))))
json.dump(tests,open('negative-controls.json','w'),indent=2)
