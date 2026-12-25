param([string]$EdgePath='C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe')
$ErrorActionPreference='Stop'
$stage=Join-Path ([IO.Path]::GetTempPath()) ('4c-carry-block-qa-'+[guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $stage | Out-Null
$src=[IO.File]::ReadAllText((Join-Path $PSScriptRoot '4c-Carry-Block-Chamber.html'))
$qa=[IO.File]::ReadAllText((Join-Path $PSScriptRoot 'qa-browser.js'))
[IO.File]::WriteAllText((Join-Path $stage 'target.html'),$src.Replace('</body>',('<script>'+$qa+'</script></body>')),[Text.UTF8Encoding]::new($false))
foreach($w in @(1440,320)){
 $wrapper=Join-Path $stage "wrapper-$w.html"
 $html='<!doctype html><meta charset="utf-8"><style>body{margin:0}iframe{display:block;border:0}</style><script>window.addEventListener("message",e=>{if(e.source!==document.querySelector("iframe").contentWindow)return;const p=document.createElement("pre");p.id="qa";p.textContent=e.data;document.body.appendChild(p)})</script><iframe src="target.html" width="'+$w+'" height="850"></iframe>'
 [IO.File]::WriteAllText($wrapper,$html,[Text.UTF8Encoding]::new($false))
 $profile=Join-Path $stage "profile-$w";$out=Join-Path $stage "dom-$w.html";$err=Join-Path $stage "err-$w.log"
 $a=@('--headless=new','--disable-gpu','--disable-background-networking','--no-first-run','--disable-extensions','--no-default-browser-check',("--user-data-dir="+$profile),'--window-size=1600,1000','--virtual-time-budget=1500','--dump-dom',([uri]$wrapper).AbsoluteUri)
 $p=Start-Process -FilePath $EdgePath -ArgumentList $a -WindowStyle Hidden -RedirectStandardOutput $out -RedirectStandardError $err -PassThru
 if(-not $p.WaitForExit(30000)){throw 'Browser timed out'}
 $m=$null;for($i=0;$i -lt 20;$i++){try{$m=[regex]::Match([IO.File]::ReadAllText($out),'<pre id="qa">(.+?)</pre>','Singleline');if($m.Success){break}}catch{};Start-Sleep -Milliseconds 250}
 if(-not $m.Success){throw 'No browser receipt'}
 $json=[Net.WebUtility]::HtmlDecode($m.Groups[1].Value);$j=$json|ConvertFrom-Json
 [IO.File]::WriteAllText((Join-Path $PSScriptRoot "browser-$w.json"),$json,[Text.UTF8Encoding]::new($false))
 [pscustomobject]@{actualWidth=$j.width;scrollWidth=$j.scrollWidth;checks=$j.checks.Count;failures=@($j.checks|Where-Object {-not $_.pass})}|ConvertTo-Json -Depth 7
 if(@($j.checks|Where-Object {-not $_.pass}).Count -gt 0){throw 'Browser check failed'}
}
