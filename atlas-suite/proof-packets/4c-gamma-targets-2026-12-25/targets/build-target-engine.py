from fractions import Fraction
from pathlib import Path
import json,math
D=Path.cwd()
grids=[(10,'tenths'),(8,'eighths'),(4,'quarters'),(3,'thirds')]
levels={}
for den,tag in grids:
    for num in range(2*den+1):levels.setdefault(Fraction(num,den),[]).append(tag)
levels[Fraction(19999999999999,10000000000000)]=['strict-below-2 decimal']
rows=[]
for c,g in sorted(levels.items()):
    budget=c*c/4
    rows.append({'target':str(c),'decimal':format(float(c),'.15g'),'grids':g,'budget':str(budget),
                 'budget_decimal':float(budget),'radix_overhead_if_b2':2**(float(budget)/2),
                 'cap_base_needed_if_b2':3/2**(float(budget)/2),
                 'status':'LIMIT TARGET: need sub-square-root log loss' if not c else 'OPEN: no certified construction below this target'})
out={'rows':rows,'count':len(rows),'units':'binary coefficient; normalized loss-product a*b/ln(2)','scope':'conditional tuned two-loss model; no rank or record change','reference_c':2.505331884734,'needed_reduction_below2':1-4/(2.505331884734**2)}
(D/'targets.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
# Independently check odd-family logical obstruction for many widths.
def digits(n,B,d):return tuple(n//B**i%B for i in range(d))
def e(x,B):return sum(v*B**i for i,v in enumerate(x))
checks=0
for v in range(2,30002,3):
    B=2*v-1
    x=(1,v,0);y=(v,0,1);z=(0,v,1)
    a,b,c=map(lambda t:e(t,B),(x,y,z))
    assert 0<=a<b<c<B**3 and a+c==2*b
    assert len({sum(t*t for t in u) for u in (x,y,z)})==1
    tags=[tuple(t%3 for t in u) for u in (x,y,z)]
    assert len(set(tags))==3 and any(sum(col)%3 for col in zip(*tags))
    checks+=1
assert len(rows)==len(set(r['target'] for r in rows))
assert Fraction(19999999999999,10000000000000)**2/4<1
(D/'carry-replay.json').write_text(json.dumps({'odd_base_counterexamples':checks,'first':[7,11,15],'exact_targets':len(rows),'scope':'finite replay, analytic infinite family and conditional objective only'},indent=2)+'\n')
html='''<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>4c | Exact target ladder</title><style>
:root{color-scheme:dark;font-family:system-ui;color:#ecf5ff;background:#101722}*{box-sizing:border-box}body{margin:0}main{max-width:1180px;margin:auto;padding:20px}h1{font-size:clamp(1.65rem,4vw,2.6rem);margin:0}h2{font-size:1.2rem}p{line-height:1.5}.eyebrow{font:700 12px monospace;color:#7cddf3;letter-spacing:1.5px}.card{border:1px solid #39475c;border-radius:12px;padding:16px;background:#182434;margin:14px 0}.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(210px,1fr));gap:12px}.metric{font-size:1.7rem;font-weight:750;color:#7cddf3}.warn{color:#ffd18c}.ok{color:#83e6bb}button,select,input{font:inherit}button,select{background:#24354a;color:#ecf5ff;border:1px solid #536779;border-radius:7px;padding:8px}button[aria-pressed=true]{border-color:#7cddf3;background:#235267}button:focus-visible,select:focus-visible,input:focus-visible{outline:2px solid #83e6bb}input[type=range]{width:100%}label{display:block;margin:12px 0}.scroll{overflow:auto;max-height:530px;border:1px solid #39475c}table{border-collapse:collapse;width:100%;font-size:.88rem}th,td{padding:10px;text-align:left;border-bottom:1px solid #39475c}th{position:sticky;top:0;background:#23344a}code{overflow-wrap:anywhere;color:#a5efff}.chart{display:grid;gap:8px}.barline{display:grid;grid-template-columns:5rem 1fr 4rem;gap:8px;align-items:center}.bar{height:9px;background:#31465d;border-radius:10px;overflow:hidden}.bar span{display:block;height:100%;background:#79d8ec}.subtle{color:#a8bfd3}.tag{font-size:.78rem;color:#ffd18c}a{color:#7cddf3}@media(max-width:500px){main{padding:12px}th,td{padding:7px}.barline{grid-template-columns:3rem 1fr 3rem}}
</style><main><div class="eyebrow">ERDŐS 142 / 4c / PROOF TARGET ENGINE</div><h1>Below 2, to zero</h1><p>Exact rational targets, conditional budgets, and falsification gates. No fabricated improvements; all listed targets remain open in this project.</p>
<div class="grid"><div class="card"><span>Classical mixed-width single shell</span><div class="metric">2√2</div><span class="tag">Scoped analytic barrier</span></div><div class="card"><span>Current starred reference</span><div class="metric">2.505331884734*</div><span class="tag">Historical candidate, not exact constant</span></div><div class="card"><span>Target &lt; 2</span><div class="metric">36.2721%</div><span>Required normalized loss-product reduction vs reference, under two-loss model.</span></div></div>
<section class="card"><h2>Loss engine (conditional)</h2><p>When <code>log N ~ d log m</code> and <code>loss ≤ a·d + b·log m + o(d + log m)</code>, optimized binary coefficient is at most <code>2√(a·b/ln 2)</code> if the tuning and transfer are justified.</p>
<label>Encoding overhead per coordinate <strong id="aval"></strong><input id="a" type="range" min="1" max="2.5" step=".001" value="1.414"></label><label>Shell-loss exponent b <strong id="bval"></strong><input id="b" type="range" min=".125" max="4" step=".125" value="2"></label><div class="metric" id="cval"></div><div id="modelstatus" class="warn"></div><p class="subtle">Sliders are necessary numerical design targets, not validated constructions. Zero requires a scale-dependent vanishing loss product or another sub-√log mechanism.</p></section>
<section class="card"><h2>Exact ladder</h2><div id="filters"><button data-filter="all" aria-pressed="true">All</button> <button data-filter="tenths" aria-pressed="false">Tenths</button> <button data-filter="eighths" aria-pressed="false">Eighths</button> <button data-filter="quarters" aria-pressed="false">Quarters</button> <button data-filter="thirds" aria-pressed="false">Thirds</button></div><p id="count"></p><div class="scroll"><table><thead><tr><th>Target C</th><th>Exact product budget C²/4</th><th>Maximum overhead if b=2</th><th>Required cap base if b=2</th><th>Evidence</th></tr></thead><tbody id="rows"></tbody></table></div></section>
<section class="card"><h2>Carry transfer test</h2><p><strong class="warn">Refuted shortcut:</strong> ternary digit strings (1,2,0), (2,0,1), (0,2,1) have norm²=5, are a cap set in F₃³, yet encode 7, 11, 15 in ordinary base 3. For B=2v−1 and v≡2 mod 3, the same permutations give infinitely many such traps. Thus cap-set labels plus same Euclidean score do not suffice.</p><p>Conditional route: if genuinely carry-safe tags retain density (κ/3)^d and leave only m^(2+o(1)) admissible score classes, optimized binary C=2√(2 log(3/κ)/ln2). Need κ&gt;3/√2. Known κ from tensor 112-cap in F₃⁶ gives model C≈1.8982, but transfer is missing. The historical 4a 2.2304 candidate would give model 1.8496, not a proved 4c bound.</p><p><strong>Falsification criteria:</strong> test all nonzero carry states on finite blocks including boundary alignments; prove concatenation and injectivity, score-class bound and density retention for all heights; independently replay. A global midpoint-preserving map from an interval into F₃ᵈ has image size ≤3, so the tag map must exploit restricted geometric configurations rather than all integer 3-APs.</p></section>
<section class="card"><h2>Other routes</h2><ul><li>Γ/ℓp geometry: exact normalization alone cannot break the single ordinary Euclidean-shell wall; subquadratic integer strictly convex score range is impossible.</li><li>Coupled shells and nonseparable carry transitions: need the entire gain/cost proof, not a scalar decimal fit.</li><li>Zero: exhibit an all-scale construction losing o(√log N); no fixed positive loss-product model proves zero.</li></ul></section>
</main><script id="target-data" type="application/json">'''+json.dumps(out,separators=(',',':'))+'''</script><script>
const data=JSON.parse(document.getElementById('target-data').textContent),rows=document.getElementById('rows');
function render(filter){let list=data.rows.filter(r=>filter==='all'||r.grids.includes(filter));rows.replaceChildren(...list.map(r=>{let tr=document.createElement('tr');for(let text of [r.target+' ('+r.decimal+')',r.budget, r.target==='0'?'limit only':r.radix_overhead_if_b2.toFixed(9),r.target==='0'?'limit only':r.cap_base_needed_if_b2.toFixed(9),r.target==='0'?'OPEN LIMIT':'OPEN / conditional']){let td=document.createElement('td');td.textContent=text;tr.append(td)}return tr}));document.getElementById('count').textContent=list.length+' exact rational targets shown';}
document.querySelectorAll('[data-filter]').forEach(b=>b.onclick=()=>{document.querySelectorAll('[data-filter]').forEach(k=>k.setAttribute('aria-pressed',k===b));render(b.dataset.filter)});
function recalc(){let a=document.getElementById('a').valueAsNumber,b=document.getElementById('b').valueAsNumber,C=2*Math.sqrt(Math.log(a)*b/Math.log(2));document.getElementById('aval').textContent=a.toFixed(3);document.getElementById('bval').textContent=b.toFixed(3);document.getElementById('cval').textContent=C.toFixed(9);document.getElementById('modelstatus').textContent=C<2?'Numerically below 2; still needs a valid construction and transfer.':'Does not meet strict sub-2 model target.'}
document.getElementById('a').oninput=recalc;document.getElementById('b').oninput=recalc;render('all');recalc();
</script></html>'''
(D/'4c-Exact-Target-Engine.html').write_text(html,encoding='utf8')
print(len(rows),checks)
