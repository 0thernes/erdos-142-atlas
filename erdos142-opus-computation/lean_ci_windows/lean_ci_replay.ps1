# Windows port of grok-dossier/lean-ci/run_all.sh + expect.sh.
# Compiles the source manifest of run_all.sh in its dependency waves against the
# pinned Mathlib of grok-dossier/lean-ci (official cache), without editing any source.
# Usage: pwsh -NoProfile -File lean_ci_replay.ps1 -Root <repository root> [-Work <work dir>]
#   -Work defaults to the "work" folder next to this script, which lean_elab.ps1 reads.
#   The work folder is deleted and recreated on every run.
param(
  [Parameter(Mandatory)] [string] $Root,
  [string] $Work = (Join-Path $PSScriptRoot 'work'),
  [int] $Jobs = 1
)
$ErrorActionPreference = 'Stop'
$Root = (Resolve-Path -LiteralPath $Root).Path.TrimEnd('\')
$Work = [IO.Path]::GetFullPath($Work, (Get-Location).Path).TrimEnd('\')
. (Join-Path $PSScriptRoot 'mathlib_lock.ps1')
# Parallel Mathlib imports exhaust commit memory on this machine (std::bad_alloc), so files run one
# at a time under the machine-wide lock that agents' lean_elab.ps1 runs also take.
$Jobs = 1
$ci = Join-Path $Root 'grok-dossier\lean-ci'
$runAll = Get-Content -LiteralPath (Join-Path $ci 'run_all.sh') -Raw

# Parse WAVE1..WAVE4 from run_all.sh so the file list stays the source manifest.
$waves = @()
foreach ($m in [regex]::Matches($runAll, 'WAVE(\d)="([^"]*)"', 'Singleline')) {
  $waves += ,@($m.Groups[2].Value -split '\s+' | Where-Object { $_ })
}
if ($waves.Count -ne 4) { throw "expected 4 waves in run_all.sh, found $($waves.Count)" }
$files = @($waves | ForEach-Object { $_ })

if (Test-Path -LiteralPath $Work) { Remove-Item -LiteralPath $Work -Recurse -Force }
New-Item -ItemType Directory -Path $Work | Out-Null

$manifest = foreach ($f in $files) {
  $src = Join-Path $Root ($f -replace '/', '\')
  Copy-Item -LiteralPath $src -Destination $Work
  $h = (Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash.ToLower()
  "$h  $f"
}
$manifest | Set-Content -LiteralPath (Join-Path $Work 'SOURCES.sha256') -Encoding utf8

Push-Location -LiteralPath $ci
try {
  $leanExe = (& elan which lean).Trim()
  $leanVer = (& $leanExe --version | Select-Object -First 1)
  "NOTE: to elaborate files yourself, use ..\lean_elab.ps1 (one Mathlib-importing lean.exe at a time, machine-wide lock; parallel imports run out of memory here)." | Set-Content -LiteralPath (Join-Path $Work 'ENV.txt') -Encoding utf8
  "lean: $leanExe" | Add-Content -LiteralPath (Join-Path $Work 'ENV.txt') -Encoding utf8
  "version: $leanVer" | Add-Content -LiteralPath (Join-Path $Work 'ENV.txt') -Encoding utf8
  # Same prerequisite as run_all.sh.
  $pre = & lake build FormalConjecturesForMathlib.Combinatorics.AP.Basic 2>&1
  $pre | Set-Content -LiteralPath (Join-Path $Work 'prebuild.log') -Encoding utf8
  "prebuild exit: $LASTEXITCODE" | Add-Content -LiteralPath (Join-Path $Work 'ENV.txt') -Encoding utf8
  # 'lake env' with no command prints the environment it would set.
  $lpLine = @(& lake env 2>&1 | Where-Object { $_ -match '^LEAN_PATH=' }) | Select-Object -First 1
  if (-not $lpLine) { throw 'could not read LEAN_PATH from lake env' }
  $lp = ([string]$lpLine).Substring('LEAN_PATH='.Length).Trim()
  "LEAN_PATH(lake): $lp" | Add-Content -LiteralPath (Join-Path $Work 'ENV.txt') -Encoding utf8
  $env:LEAN_PATH = "$lp;$Work"

  $results = @{}
  foreach ($wave in $waves) {
    $queue = [System.Collections.Generic.Queue[string]]::new()
    $wave | ForEach-Object { $queue.Enqueue($_) }
    $running = @()
    while ($queue.Count -gt 0 -or $running.Count -gt 0) {
      while ($queue.Count -gt 0 -and $running.Count -lt $Jobs) {
        $f = $queue.Dequeue()
        $b = [IO.Path]::GetFileNameWithoutExtension($f)
        Enter-MathlibLock -Owner "lean_ci_replay $b"
        $null = Wait-FreeCommit -MinGB 7 -MaxMinutes 10
        $t0 = Get-Date
        # --root: Lean derives the module name from the path under this root (run_all.sh gets the
        # same effect by working inside lean-ci/work); imports such as "import FV142BridgeB" then resolve.
        $p = Start-Process -FilePath $leanExe -ArgumentList @("`"--root=$Work`"", '-o', "`"$Work\$b.olean`"", "`"$Work\$b.lean`"") `
          -RedirectStandardOutput "$Work\$b.out" -RedirectStandardError "$Work\$b.err" -NoNewWindow -PassThru
        $running += [pscustomobject]@{ f = $f; b = $b; p = $p; t0 = $t0 }
      }
      Start-Sleep -Milliseconds 500
      $still = @()
      foreach ($r in $running) {
        if ($r.p.HasExited) {
          $r.p.WaitForExit()
          Exit-MathlibLock
          $secs = [Math]::Round(((Get-Date) - $r.t0).TotalSeconds, 1)
          $log = @()
          if (Test-Path -LiteralPath "$Work\$($r.b).out") { $log += Get-Content -LiteralPath "$Work\$($r.b).out" -Encoding utf8 }
          if (Test-Path -LiteralPath "$Work\$($r.b).err") { $log += Get-Content -LiteralPath "$Work\$($r.b).err" -Encoding utf8 }
          $log | Set-Content -LiteralPath "$Work\$($r.b).log" -Encoding utf8
          $rc = $r.p.ExitCode
          $ne = @($log | Where-Object { $_ -match ': error' }).Count
          $ns = @($log | Where-Object { $_ -match "declaration uses .sorry." }).Count
          $na = @($log | Where-Object { $_ -match 'sorryAx' }).Count
          $tamper = ''
          if ($r.f -eq 'opus-dossier/lean/TamperMustFail.lean') {
            $tamper = ' tamper=unexpected'
            if ((@($log | Where-Object { $_ -like '*: error: Type mismatch*' }).Count -gt 0) -and
                (@($log | Where-Object { $_ -match '^\s*IsEquivalent\.refl\s*$' }).Count -gt 0)) { $tamper = ' tamper=type-mismatch' }
          }
          $results[$r.f] = "RESULT $($r.f) rc=$rc errors=$ne sorry_warnings=$ns sorryAx_theorems=$na$tamper"
          "{0}  {1,7}s  {2}" -f (Get-Date).ToString('HH:mm:ss'), $secs, $results[$r.f] | Add-Content -LiteralPath "$Work\progress.txt" -Encoding utf8
        } else { $still += $r }
      }
      $running = $still
    }
  }
} finally { Pop-Location }

$lines = foreach ($f in $files) { $results[$f] }
$lines | Set-Content -LiteralPath "$Work\results.txt" -Encoding utf8

# expect.sh, ported.
$fail = @()
foreach ($f in $files) {
  $l = $results[$f]
  if (-not $l) { $fail += "missing source $f"; continue }
  $parts = $l -split ' '
  $tamper = $f -eq 'opus-dossier/lean/TamperMustFail.lean'
  if ($tamper) {
    if ($parts[2] -ne 'rc=1' -or $parts[3] -ne 'errors=1' -or $parts[6] -ne 'tamper=type-mismatch') { $fail += "expected the false-equivalence type mismatch for $f" }
  } elseif ($parts[2] -ne 'rc=0' -or $parts[3] -ne 'errors=0') {
    $fail += "compilation failed for $f"
  } elseif (($f -like 'grok-dossier/lean-ci/proofs/*' -or $f -eq 'docs/research/HistoricalFindings.lean') -and
            ($parts[4] -ne 'sorry_warnings=0' -or $parts[5] -ne 'sorryAx_theorems=0')) {
    $fail += "unproved declaration in $f"
  }
}
if ($fail.Count -eq 0) { "Verified $($files.Count) Lean compilation receipts." | Tee-Object -FilePath "$Work\expect.txt" }
else { ($fail | ForEach-Object { "Invalid Lean receipt: $_" }) | Tee-Object -FilePath "$Work\expect.txt" }
