# Windows port of grok-dossier/lean-ci/run_all.sh + expect.sh.
# Compiles the source manifest of run_all.sh in its dependency waves against the
# pinned Mathlib of grok-dossier/lean-ci (official cache), without editing any source.
# Usage: pwsh -NoProfile -File lean_ci_replay.ps1 -Root <repository root> [-Work <work dir>]
#   -Work defaults to the "work" folder next to this script, which lean_elab.ps1 reads.
#   Supply an empty directory or reuse a previous replay's managed directory.
# Each compile runs one at a time under the machine-wide Mathlib lock, inside a Windows Job Object
# whose commit cap is at most -MaxGB, at least -MinGB, and never more than free commit memory minus
# 5 GB minus the caps of other capped jobs (capped_common.ps1). A file that gets no such slot within
# -MemoryWaitMinutes is reported "skipped-low-memory" and fails the receipt check; nothing runs uncapped.
param(
  [Parameter(Mandatory)] [string] $Root,
  [string] $Work = (Join-Path $PSScriptRoot 'work'),
  [int] $Jobs = 1,
  [double] $MaxGB = 10,
  [double] $MinGB = 6,
  [double] $HeadroomGB = 5,
  [int] $WaitMinutes = 45,
  [int] $MemoryWaitMinutes = $WaitMinutes,
  [switch] $ListSources
)
$ErrorActionPreference = 'Stop'
$Root = (Resolve-Path -LiteralPath $Root).Path.TrimEnd('\')
$Work = [IO.Path]::GetFullPath($Work, (Get-Location).Path).TrimEnd('\')
. (Join-Path $PSScriptRoot 'mathlib_lock.ps1')
. (Join-Path $PSScriptRoot 'capped_common.ps1')
# Parallel Mathlib imports exhaust commit memory on this machine (std::bad_alloc, and on 2026-12-01 two
# Claude Code sessions died of it), so -Jobs is kept for compatibility but ignored: one file at a time.
$Jobs = 1
$ci = Join-Path $Root 'grok-dossier\lean-ci'
$runAll = Get-Content -LiteralPath (Join-Path $ci 'run_all.sh') -Raw

# Read the declarative subset used by run_all.sh. Reject partial parses before
# touching the work directory. This also keeps the port independent of Bash.
$waves = @()
$refs = @()
foreach ($m in [regex]::Matches($runAll, '(?m)^WAVE([0-9]+)="([^"]*)"\r?$')) {
  $id = $waves.Count + 1
  if ($m.Groups[1].Value -cne [string]$id) { throw "Expected WAVE$id in dependency order" }
  $sources = @($m.Groups[2].Value.Trim() -split '\s+')
  foreach ($src in $sources) {
    if ($src -cnotmatch '^(?:[a-zA-Z0-9_-][a-zA-Z0-9_.-]*/)*[a-zA-Z0-9_-][a-zA-Z0-9_.-]*\.lean$') {
      throw "Invalid source in WAVE$id"
    }
  }
  $waves += ,$sources
  $refs += '$WAVE' + $id
}
$lists = [regex]::Matches($runAll, '(?m)^FILES="([^"]*)"\r?$')
if (-not $waves.Count -or $lists.Count -ne 1 -or
    (($lists[0].Groups[1].Value.Trim() -split '\s+') -join ' ') -cne ($refs -join ' ')) {
  throw 'Dependency waves disagree with FILES in run_all.sh'
}
$files = @($waves | ForEach-Object { $_ })

if (@($files | Group-Object { [IO.Path]::GetFileName($_) } | Where-Object Count -gt 1).Count) {
  throw 'Duplicate Lean module basenames in the manifest'
}
if ($ListSources) { $files; return }
Enter-MathlibLock -Owner 'manifest replay' -WaitMinutes $WaitMinutes
try {
  [void][IO.Directory]::CreateDirectory($Work)
  $contents = @(Get-ChildItem -LiteralPath $Work -Force)
  if ($contents.Count) {
    $previous = Join-Path $Work 'SOURCES.sha256'
    if (-not [IO.File]::Exists($previous) -or (Get-Item -LiteralPath $Work).LinkType) {
      throw 'Use an empty work folder or the managed output of a previous replay.'
    }
    $owned = @('ENV.txt','SOURCES.sha256','expect.txt','results.txt','progress.txt','prebuild.log','version.log','lake-env.log')
    foreach ($line in Get-Content -LiteralPath $previous) {
      if ($line -notmatch '^[0-9a-f]{64}  .+\.lean$') { throw 'Invalid previous replay manifest' }
      $base = [IO.Path]::GetFileNameWithoutExtension($line.Substring(66))
      foreach ($ext in 'lean','olean','olean.private','olean.server','ilean','ir','log','out','err') {
        $owned += "$base.$ext"
      }
    }
    foreach ($item in $contents) {
      if ($item.PSIsContainer -or $item.LinkType -or $item.Name -notin $owned) {
        throw "Unexpected entry in the replay work folder: $($item.Name)"
      }
    }
    foreach ($item in $contents) { [IO.File]::Delete($item.FullName) }
  }

  $manifest = foreach ($f in $files) {
    $src = Join-Path $Root ($f -replace '/', '\')
    Copy-Item -LiteralPath $src -Destination $Work
    $copy = Join-Path $Work ([IO.Path]::GetFileName($f))
    $h = (Get-FileHash -LiteralPath $copy -Algorithm SHA256).Hash.ToLowerInvariant()
    "$h  $f"
  }
  $manifest | Set-Content -LiteralPath (Join-Path $Work 'SOURCES.sha256') -Encoding utf8

  function Invoke-ReplayTool([string] $Owner, [string] $Exe, [string[]] $Arguments, [string] $WorkDir, [string] $LogFile) {
    $slot = $null
    try {
      $slot = Enter-CappedSlot -MaxGB $MaxGB -MinGB $MinGB -HeadroomGB $HeadroomGB -WaitMinutes $MemoryWaitMinutes -Owner $Owner
      if (-not $slot) {
        "skipped-low-memory owner=$Owner min_gib=$MinGB headroom_gib=$HeadroomGB free_commit_gib=$(Get-FreeCommitGB) wait_minutes=$MemoryWaitMinutes" |
          Set-Content -LiteralPath $LogFile -Encoding utf8
        return $null
      }
      $r = Invoke-CappedProcess -Exe $Exe -Arguments $Arguments -WorkDir $WorkDir -LogFile $LogFile -CapGB $slot.CapGB
      $r | Add-Member -NotePropertyName FreeGB -NotePropertyValue $slot.FreeGB
      return $r
    } finally { Exit-CappedSlot $slot }
  }

  Push-Location -LiteralPath $ci
  try {
    $leanExe = (& elan which lean).Trim()
    $lakeExe = (& elan which lake).Trim()
    $version = Invoke-ReplayTool -Owner 'lean version' -Exe $leanExe -Arguments @('--version') -WorkDir $ci -LogFile "$Work\version.log"
    if (-not $version) { throw (Get-Content -LiteralPath "$Work\version.log" -Raw) }
    if ($version.ExitCode) { throw "Capped Lean version query failed with exit $($version.ExitCode)" }
    $leanVer = Get-Content -LiteralPath "$Work\version.log" -First 1
    "NOTE: to elaborate files yourself, use ..\lean_elab.ps1 (one Mathlib-importing lean.exe at a time, machine-wide lock, commit-capped; parallel imports run out of memory here)." | Set-Content -LiteralPath (Join-Path $Work 'ENV.txt') -Encoding utf8
    "lean: $leanExe" | Add-Content -LiteralPath (Join-Path $Work 'ENV.txt') -Encoding utf8
    "version: $leanVer" | Add-Content -LiteralPath (Join-Path $Work 'ENV.txt') -Encoding utf8
    # Same prerequisite as run_all.sh (a no-op when it is already built), also capped.
    $pre = Invoke-ReplayTool -Owner 'lean_ci_replay prebuild' -Exe $lakeExe -Arguments @('build', 'FormalConjecturesForMathlib.Combinatorics.AP.Basic') -WorkDir $ci -LogFile (Join-Path $Work 'prebuild.log')
    "prebuild exit: $(if ($pre) { $pre.ExitCode } else { 'skipped-low-memory' })" | Add-Content -LiteralPath (Join-Path $Work 'ENV.txt') -Encoding utf8
    if (-not $pre -or $pre.ExitCode) { throw 'Capped Mathlib prebuild did not complete successfully' }
    # 'lake env' with no command prints the environment it would set.
    $environment = Invoke-ReplayTool -Owner 'lake env' -Exe $lakeExe -Arguments @('env') -WorkDir $ci -LogFile "$Work\lake-env.log"
    if (-not $environment -or $environment.ExitCode) { throw 'Capped lake env failed' }
    $lpLine = Get-Content -LiteralPath "$Work\lake-env.log" | Where-Object { $_ -match '^LEAN_PATH=' } | Select-Object -First 1
    if (-not $lpLine) { throw 'could not read LEAN_PATH from lake env' }
    $lp = ([string]$lpLine).Substring('LEAN_PATH='.Length).Trim()
    "LEAN_PATH(lake): $lp" | Add-Content -LiteralPath (Join-Path $Work 'ENV.txt') -Encoding utf8
    $env:LEAN_PATH = "$lp;$Work"

    $results = @{}
    foreach ($wave in $waves) {
      foreach ($f in $wave) {
        $b = [IO.Path]::GetFileNameWithoutExtension($f)
        # --root: Lean derives the module name from the path under this root (run_all.sh gets the
        # same effect by working inside lean-ci/work); imports such as "import FV142BridgeB" then resolve.
        $r = Invoke-ReplayTool -Owner "lean_ci_replay $b" -Exe $leanExe -Arguments @("--root=$Work", '-o', "$Work\$b.olean", "$Work\$b.lean") -WorkDir $Work -LogFile "$Work\$b.log"
        if (-not $r) {
          $results[$f] = "RESULT $f rc=skipped-low-memory errors=? sorry_warnings=? sorryAx_theorems=?"
          "{0}  skipped  {1}" -f (Get-Date).ToString('HH:mm:ss'), $results[$f] | Add-Content -LiteralPath "$Work\progress.txt" -Encoding utf8
          continue
        }
        $log = Get-Content -LiteralPath "$Work\$b.log" -Encoding utf8
        $ne = @($log | Where-Object { $_ -match ': error' }).Count
        $ns = @($log | Where-Object { $_ -match "declaration uses .sorry." }).Count
        $na = @($log | Where-Object { $_ -match 'sorryAx' }).Count
        $tamper = ''
        if ($f -eq 'opus-dossier/lean/TamperMustFail.lean') {
          $tamper = ' tamper=unexpected'
          if ((@($log | Where-Object { $_ -like '*: error: Type mismatch*' }).Count -gt 0) -and
              (@($log | Where-Object { $_ -match '^\s*IsEquivalent\.refl\s*$' }).Count -gt 0)) { $tamper = ' tamper=type-mismatch' }
        }
        $results[$f] = "RESULT $f rc=$($r.ExitCode) errors=$ne sorry_warnings=$ns sorryAx_theorems=$na$tamper"
        "{0}  {1,7}s  peak {2} GB of cap {3} GB (free {4} GB at start)  {5}" -f (Get-Date).ToString('HH:mm:ss'), $r.Seconds, $r.PeakGB, $r.CapGB, $r.FreeGB, $results[$f] | Add-Content -LiteralPath "$Work\progress.txt" -Encoding utf8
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
    if ($parts[2] -eq 'rc=skipped-low-memory') {
      $fail += "not compiled (insufficient free memory) for $f"
    } elseif ($tamper) {
      if ($parts[2] -ne 'rc=1' -or $parts[3] -ne 'errors=1' -or $parts[6] -ne 'tamper=type-mismatch') { $fail += "expected the false-equivalence type mismatch for $f" }
    } elseif ($parts[2] -ne 'rc=0' -or $parts[3] -ne 'errors=0') {
      $fail += "compilation failed for $f"
    } elseif (($f -like 'grok-dossier/lean-ci/proofs/*' -or $f -in @('docs/research/HistoricalFindings.lean','erdos142-opus-computation/lean_drafts/FV142BridgeA.lean')) -and
              ($parts[4] -ne 'sorry_warnings=0' -or $parts[5] -ne 'sorryAx_theorems=0')) {
      $fail += "unproved declaration in $f"
    }
  }
  if ($fail.Count -eq 0) { "Verified $($files.Count) Lean compilation receipts." | Tee-Object -LiteralPath "$Work\expect.txt" }
  else { ($fail | ForEach-Object { "Invalid Lean receipt: $_" }) | Tee-Object -LiteralPath "$Work\expect.txt"; exit 1 }
} finally { Exit-MathlibLock }
