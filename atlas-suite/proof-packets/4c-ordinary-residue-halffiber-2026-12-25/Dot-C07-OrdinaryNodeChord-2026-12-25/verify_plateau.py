from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,sys
profile=Path(sys.argv[1]);chart=Path(sys.argv[2]);packet=Path(sys.argv[3]) if len(sys.argv)>3 else Path(__file__).parent
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
r=json.loads((packet/'plateau-source-receipt.json').read_text(encoding='utf8'))
assert sha(profile)=='911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b'
assert sha(chart)==r['marked_last_certificate_sha256']
d=json.loads(profile.read_text(encoding='utf8'));c=json.loads(chart.read_text(encoding='utf8'))
assert c['profile_sha256']==sha(profile)
assert c['bin']==23 and c['class']==0 and c['both_classes_identical'] is True
assert Q(c['normalized_left'])==0 and Q(c['normalized_right'])==1
assert Q(c['right'])==Q(r['T'])
assert Q(d['h_knots_0'][-1],d['unit'])==Q(d['h_knots_1'][-1],d['unit'])==Q(r['H0_T'])==Q(r['H1_T'])==1
actual=Q(c['actual_source_point_values'][-1]);assert actual==Q(r['actual_source_residual_at_T'])>0
print(json.dumps({'status':'PASS','marked_final_chart_sha256':sha(chart),'profile_sha256':sha(profile),'both_endpoint_profile_values':'1','actual_endpoint_residual_positive':True,'scope':'exact scalar endpoint and pinned source saturation receipt only; no physical envelope formalization'}))
