"""Receipt-summary consistency only; no raw-input or kernel verification."""
from pathlib import Path
import json,re
P=Path(__file__).resolve().parent
s=json.loads((P/'receipt-summary.json').read_text(encoding='utf-8-sig'))
t=s['paired_trace'];i=s['integer_semantic_binding']
assert s['schema']=='4c-safe-receipt-summary-v1'
for obj in (s['source'],t,i):
 for key,val in obj.items():
  if key.endswith('sha256'):assert re.fullmatch('[0-9a-f]{64}',val)
assert re.fullmatch('[0-9a-f]{40}',s['source']['commit'])
assert t['physical_charts']+t['restricted_corrections']==t['chart_receipts']==t['review_chart_midpoints']==222
assert t['source_rows']==t['review_row_midpoints']==2000
assert t['actual_subintervals']==t['review_full_range_budgets']==3996
assert t['branch_partitions']==2*t['chart_receipts']
assert t['primary_mutations_rejected']==t['review_mutations_rejected']==4
assert i['metadata_chunks']*64>=i['metadata_node_cover']
assert not any([t['typed_ast_elaborated'],t['full_source_volume_lean_binding'],i['all_node_kernel_completed'],i['fresh_whole_kernel_replay']])
assert all(s[k] is False for k in ('full_hBase_claim','full_hPre_hMark_claim','global_coefficient_claim','upstream_acceptance_claim','portable_raw_replay'))
print('PASS receipt metadata consistency only; no proof replay')
