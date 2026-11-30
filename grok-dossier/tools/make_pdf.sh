#!/bin/sh
# WHITE_PAPER.md -> HTML (python-markdown) -> PDF (headless Chrome). pandoc/weasyprint absent on the box (R66).
set -e
cd "$(dirname "$0")/.."
/workspace/tools/venv/bin/python -c "
import markdown;import re;b=markdown.markdown(re.sub(r'(?m)^  - ','    - ',open('WHITE_PAPER.md').read()),extensions=['tables'])
open('/tmp/wp.html','w').write('<html><head><meta charset=utf-8><style>body{font-family:serif;font-size:10.5pt;margin:2em}table{border-collapse:collapse;font-size:9pt}td,th{border:1px solid #999;padding:3px}code{font-size:9pt}</style></head><body>'+b+'</body></html>')"
google-chrome --headless=new --no-sandbox --disable-gpu --no-pdf-header-footer --print-to-pdf=WHITE_PAPER.pdf /tmp/wp.html 2>/dev/null
