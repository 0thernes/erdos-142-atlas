set -e
# Edition 2.1 is frozen (v0.4.0). The white paper continues as P1 in papers/suite/ (python papers/suite/build.py).
if [ "${REBUILD_EDITION21:-0}" != 1 ]; then echo "edition 2.1 is frozen; build papers/suite instead (REBUILD_EDITION21=1 to override)"; exit 0; fi
cd "$(dirname "$0")"
python3 appendix.py
FILES="src/00_front.md src/01_intro.md src/03_defs.md src/05_thm.md src/06_records.md src/07_novelty.md src/08_errata.md src/09_repro.md src/10_attr.md src/11_open.md src/12_statements.md src/13_refs.md src/14_appendix.md"
pandoc $FILES --citeproc --bibliography=src/refs.bib --number-sections -t gfm -o body.md.tmp
python3 - <<'PY'
import re
src=open('src/00_front.md',encoding='utf-8').read()
y=src.split('---')[1]
import json
def field(name):
    m=re.search(r'^'+name+r': "(.*)"$',y,re.M); return m.group(1) if m else ''
authors=re.findall(r'^  - "(.*)"$',y,re.M)
ab=y.split('abstract: |',1)[1]
ab='\n'.join(l[2:] if l.startswith('  ') else l for l in ab.split('\n')).strip()
head='# '+field('title')+'\n\n*'+field('subtitle')+'*\n\n'+'  \n'.join(authors)+'\n\n'+field('date')+'\n\n## Abstract\n\n'+ab+'\n\n'
body=open('body.md.tmp',encoding='utf-8').read().split('\n')
a=b=0;fence=False;out=[]
for l in body:
    if l.startswith('```'): fence=not fence
    if not fence and l.startswith('# ') and l[2:].strip() not in ('Claims ledger','References') and not l[2:].startswith('Appendix'):
        a+=1;b=0;l='# '+str(a)+' '+l[2:]
    elif not fence and l.startswith('## ') and a>0:
        b+=1;l='## '+str(a)+'.'+str(b)+' '+l[3:]
    out.append(l)
open('../WHITE_PAPER_edition2.1.md','w',encoding='utf-8').write(head+'\n'.join(out))
PY
rm -f body.md.tmp
pandoc $FILES -s --citeproc --bibliography=src/refs.bib --number-sections --lua-filter=widths.lua --toc --toc-depth=2 \
  --pdf-engine=xelatex -V documentclass=article -V geometry:margin=2.2cm -V fontsize=10pt \
  -V mainfont="TeX Gyre Pagella" -V mathfont="TeX Gyre Pagella Math" -V monofont="DejaVu Sans Mono" -V linkcolor=blue -V urlcolor=blue \
  -H header.tex -o ../WHITE_PAPER_edition2.1.pdf
