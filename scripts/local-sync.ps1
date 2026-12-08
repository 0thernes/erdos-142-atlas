<#
.SYNOPSIS
  Sync the local Erdos #142 atlas checkout with GitHub and run the same checks the required Grok workflows run.

.DESCRIPTION
  PowerShell 5.1 and PowerShell 7 compatible. Intended for the Windows workstation
  (git, a logged-in gh, plenty of RAM). The script never rebases, never force-pushes,
  never writes git config, and never prints tokens, secrets, or email addresses.

  Default steps:
    1. Preflight (git, gh auth, Python, just, optional elan/lake, free RAM).
    2. Auto-stash local changes (including untracked, not ignored).
    3. git fetch and git pull --ff-only origin main. If main has diverged, stop
       with recovery guidance. Then git push origin main when this checkout is ahead.
    4. just ci-local, or the same Python checks if just is missing.
    5. Print recent Actions runs on main, the latest release, and the repo About.
    6. Restore the stash.
  Optional -Lean also runs just lean-mathlib and, when at least 14 GiB of RAM is
  free, compiles GrokMaxCardEnumTable (about 12 GiB RSS; not in default CI).
  Optional -Certs runs just certs. Optional -Release vX.Y.Z creates a GitHub
  release for an already-pushed tag (five paper PDFs + SHA256SUMS) only when
  every required local check passed. It will not create or move a tag.

  Every git invocation passes -c core.fsmonitor=false -c core.preloadIndex=true
  -c gc.auto=0 and is killed if it exceeds -GitTimeoutSec (default 180), which
  guards against previously observed hangs on the Z: checkout. A timestamped
  log is written under .tmp/local-sync/. -DryRun plans the same steps without
  changing the tree, writing to remotes, or creating a release.

.PARAMETER RepoPath
  Repository root. Default is the workstation checkout on Z:.

.PARAMETER Lean
  Run the Mathlib Lean wave and, if enough RAM is free, GrokMaxCardEnumTable.

.PARAMETER Certs
  Run the certificate inventory and SA_R2 dual-certificate replay.

.PARAMETER Release
  Existing tag (vX.Y.Z or X.Y.Z) to publish as a GitHub release after checks pass.

.PARAMETER DryRun
  Preflight and plan only.

.PARAMETER GitTimeoutSec
  Timeout in seconds for each git invocation. Default 180.

.EXAMPLE
  .\scripts\local-sync.ps1

.EXAMPLE
  .\scripts\local-sync.ps1 -RepoPath 'D:/src/erdos-142-atlas' -Lean -Certs -DryRun

.EXAMPLE
  .\scripts\local-sync.ps1 -Release v0.8.0
#>
[CmdletBinding()]
[Diagnostics.CodeAnalysis.SuppressMessageAttribute('PSAvoidUsingWriteHost', '', Justification='Color summary table for an interactive workstation script.')]
[Diagnostics.CodeAnalysis.SuppressMessageAttribute('PSAvoidUsingWMICmdlet', '', Justification='WMI is the fallback when CIM is unavailable on Windows PowerShell 5.1.')]
[Diagnostics.CodeAnalysis.SuppressMessageAttribute('PSUseSingularNouns', '', Justification='Names describe byte counts and check bundles.')]
param(
  [string]$RepoPath = 'Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142',
  [switch]$Lean,
  [switch]$Certs,
  [string]$Release = '',
  [switch]$DryRun,
  [int]$GitTimeoutSec = 180
)

Set-StrictMode -Version 1
$ErrorActionPreference = 'Stop'
$env:GIT_OPTIONAL_LOCKS = '0'
$env:GIT_PAGER = 'cat'
$env:PAGER = 'cat'
$env:GH_PAGER = 'cat'
$env:LC_ALL = 'C'

$PaperPdfs = @(
  'papers/suite/E142-P1-Main-White-Paper.pdf',
  'papers/suite/E142-P2-Methods-Verification-Audit.pdf',
  'papers/suite/E142-P3-Navigator.pdf',
  'papers/suite/E142-P4-Atlas.pdf',
  'papers/suite/E142-P5-Open-Problems-Risk-Register.pdf'
)
$MinTableBytes = [int64]14 * 1GB
$script:Results = New-Object System.Collections.Generic.List[object]
$script:Failed = $false
$script:ChecksPassed = $false
$script:StashRef = ''
$script:LogPath = $null
$script:LogDir = $null
$script:RepoFull = $null
$script:OrigLocation = $null

function Get-PacificStamp {
  $utc = [datetime]::UtcNow
  foreach ($id in @('Pacific Standard Time', 'America/Los_Angeles')) {
    try {
      $tz = [TimeZoneInfo]::FindSystemTimeZoneById($id)
      return ([TimeZoneInfo]::ConvertTimeFromUtc($utc, $tz)).ToString('yyyy-MM-dd HH:mm:ss') + ' US Pacific'
    } catch { $null = $_ }
  }
  return (Get-Date).ToString('yyyy-MM-dd HH:mm:ss') + ' local'
}

function Write-SyncLog {
  param(
    [string]$Message,
    [string]$Color = 'Gray'
  )
  $line = '[{0}] {1}' -f (Get-PacificStamp), $Message
  if ($script:LogPath) {
    Add-Content -LiteralPath $script:LogPath -Value $line -Encoding UTF8
  }
  try { Write-Host $line -ForegroundColor $Color } catch { Write-Host $line }
}

function Add-Step {
  param(
    [string]$Name,
    [ValidateSet('PASS', 'FAIL', 'SKIP', 'WARN')]
    [string]$Status,
    [string]$Detail
  )
  $script:Results.Add([pscustomobject]@{ Name = $Name; Status = $Status; Detail = $Detail })
  $color = 'Gray'
  if ($Status -eq 'PASS') { $color = 'Green' }
  elseif ($Status -eq 'FAIL') { $color = 'Red'; $script:Failed = $true }
  elseif ($Status -eq 'WARN') { $color = 'Yellow' }
  elseif ($Status -eq 'SKIP') { $color = 'Cyan' }
  Write-SyncLog ('{0}: {1} - {2}' -f $Status, $Name, $Detail) $color
}

function Get-FreeRamBytes {
  try {
    $os = Get-CimInstance -ClassName Win32_OperatingSystem -ErrorAction Stop
    return [int64]$os.FreePhysicalMemory * 1KB
  } catch { $null = $_ }
  try {
    $os = Get-WmiObject -Class Win32_OperatingSystem -ErrorAction Stop
    return [int64]$os.FreePhysicalMemory * 1KB
  } catch { $null = $_ }
  if (Test-Path -LiteralPath '/proc/meminfo') {
    foreach ($line in Get-Content -LiteralPath '/proc/meminfo') {
      if ($line -match '^MemAvailable:\s+(\d+)\s+kB') {
        return [int64]$Matches[1] * 1KB
      }
    }
  }
  return [int64]-1
}

function Format-Bytes([int64]$Bytes) {
  if ($Bytes -lt 0) { return 'unknown' }
  return ('{0:N1} GiB' -f ($Bytes / 1GB))
}

function Start-LocalProcess {
  param(
    [string]$File,
    [string[]]$ArgumentList,
    [string]$WorkingDirectory,
    [string]$OutFile,
    [string]$ErrFile
  )
  # Start-Process resolves -WorkingDirectory as a wildcard path, so the Z: checkout path
  # (which contains [ and ]) never resolves. Set the location literally and let the
  # child process inherit it instead.
  $pushed = $false
  if ($WorkingDirectory) {
    Push-Location -LiteralPath $WorkingDirectory
    $pushed = $true
  }
  try {
    return Start-Process -FilePath $File -ArgumentList $ArgumentList -NoNewWindow -PassThru `
      -RedirectStandardOutput $OutFile -RedirectStandardError $ErrFile
  } finally {
    if ($pushed) { Pop-Location }
  }
}

function Invoke-GitTimed {
  param(
    [string[]]$GitArgs,
    [int]$TimeoutSec = 0
  )
  if ($TimeoutSec -le 0) { $TimeoutSec = $GitTimeoutSec }
  if (-not $script:LogDir) { throw 'internal: log directory is not set' }
  $stamp = [guid]::NewGuid().ToString('N')
  $outFile = Join-Path $script:ScratchDir ("git-{0}.out" -f $stamp)
  $errFile = Join-Path $script:ScratchDir ("git-{0}.err" -f $stamp)
  $all = @('-c', 'core.fsmonitor=false', '-c', 'core.preloadIndex=true', '-c', 'gc.auto=0') + $GitArgs
  Write-SyncLog ('git {0}' -f ($GitArgs -join ' '))
  $proc = Start-LocalProcess -File 'git' -ArgumentList $all -WorkingDirectory $script:RepoFull `
    -OutFile $outFile -ErrFile $errFile
  if (-not $proc.WaitForExit($TimeoutSec * 1000)) {
    try { $proc.Kill() } catch { $null = $_ }
    throw ('git timed out after {0}s (Z: hang guard): git {1}' -f $TimeoutSec, ($GitArgs -join ' '))
  }
  $stdout = ''
  $stderr = ''
  if (Test-Path -LiteralPath $outFile) { $stdout = [System.IO.File]::ReadAllText($outFile) }
  if (Test-Path -LiteralPath $errFile) { $stderr = [System.IO.File]::ReadAllText($errFile) }
  $text = ($stdout + $stderr).TrimEnd()
  return [pscustomobject]@{ ExitCode = $proc.ExitCode; Output = $text; StdOut = $stdout.TrimEnd(); StdErr = $stderr.TrimEnd() }
}

function Invoke-GitOk {
  param([string[]]$GitArgs, [int]$TimeoutSec = 0)
  $r = Invoke-GitTimed -GitArgs $GitArgs -TimeoutSec $TimeoutSec
  if ($r.ExitCode -ne 0) {
    throw ('git {0} exited {1}{2}{3}' -f ($GitArgs -join ' '), $r.ExitCode, [Environment]::NewLine, $r.Output)
  }
  return $r.StdOut
}

function Test-Cmd([string]$Name) {
  return [bool](Get-Command $Name -ErrorAction SilentlyContinue)
}

function Resolve-Python {
  $found = Get-Command python -ErrorAction SilentlyContinue
  if ($found) { return $found.Source }
  $found = Get-Command python3 -ErrorAction SilentlyContinue
  if ($found) { return $found.Source }
  $found = Get-Command py -ErrorAction SilentlyContinue
  if ($found) { return 'py -3' }
  return $null
}

function Invoke-Logged {
  param(
    [string]$File,
    [string[]]$ArgList,
    [string]$WorkingDirectory
  )
  if (-not $WorkingDirectory) { $WorkingDirectory = $script:RepoFull }
  Write-SyncLog ('{0} {1}' -f $File, ($ArgList -join ' '))
  if ($DryRun) { return 0 }
  $stamp = [guid]::NewGuid().ToString('N')
  $outFile = Join-Path $script:ScratchDir ("cmd-{0}.out" -f $stamp)
  $errFile = Join-Path $script:ScratchDir ("cmd-{0}.err" -f $stamp)
  $proc = Start-LocalProcess -File $File -ArgumentList $ArgList -WorkingDirectory $WorkingDirectory `
    -OutFile $outFile -ErrFile $errFile
  $proc.WaitForExit()
  $stdout = ''
  $stderr = ''
  if (Test-Path -LiteralPath $outFile) { $stdout = [System.IO.File]::ReadAllText($outFile) }
  if (Test-Path -LiteralPath $errFile) { $stderr = [System.IO.File]::ReadAllText($errFile) }
  if ($stdout) { Write-SyncLog $stdout.TrimEnd() }
  if ($stderr) { Write-SyncLog $stderr.TrimEnd() }
  return $proc.ExitCode
}

function Show-Summary {
  Write-Host ''
  Write-Host ('==== local-sync summary ({0}) ====' -f (Get-PacificStamp))
  $nameW = 18
  foreach ($row in $script:Results) {
    if ($row.Name.Length -gt $nameW) { $nameW = $row.Name.Length }
  }
  $hdr = ('{0}  {1}  {2}' -f 'Step'.PadRight($nameW), 'Status', 'Detail')
  Write-Host $hdr
  Write-Host ('-' * [Math]::Min(100, $hdr.Length + 40))
  foreach ($row in $script:Results) {
    $color = 'Gray'
    if ($row.Status -eq 'PASS') { $color = 'Green' }
    elseif ($row.Status -eq 'FAIL') { $color = 'Red' }
    elseif ($row.Status -eq 'WARN') { $color = 'Yellow' }
    elseif ($row.Status -eq 'SKIP') { $color = 'Cyan' }
    $line = ('{0}  {1}  {2}' -f $row.Name.PadRight($nameW), $row.Status.PadRight(6), $row.Detail)
    try { Write-Host $line -ForegroundColor $color } catch { Write-Host $line }
    if ($script:LogPath) { Add-Content -LiteralPath $script:LogPath -Value $line -Encoding UTF8 }
  }
  if ($script:LogPath) { Write-Host ('Log: {0}' -f $script:LogPath) }
}

function Restore-StashIfAny {
  if (-not $script:StashRef) { return }
  Write-SyncLog ('Restoring stash {0}' -f $script:StashRef)
  $r = Invoke-GitTimed -GitArgs @('stash', 'pop', '--index')
  if ($r.ExitCode -ne 0) {
    $r2 = Invoke-GitTimed -GitArgs @('stash', 'pop')
    if ($r2.ExitCode -ne 0) {
      Add-Step 'Stash restore' 'FAIL' ('conflict or error restoring {0}. Keep the stash; inspect with git stash show -p and git status. Do not drop it until the files are back.' -f $script:StashRef)
      return
    }
  }
  Add-Step 'Stash restore' 'PASS' ('restored {0}' -f $script:StashRef)
  $script:StashRef = ''
}

function Get-ReleaseTag {
  param([string]$Value)
  $v = $Value.Trim()
  if ($v -notmatch '^v?\d+\.\d+\.\d+$') {
    throw ('-Release must look like v0.8.0 or 0.8.0, not "{0}"' -f $Value)
  }
  if ($v -notlike 'v*') { $v = 'v' + $v }
  return $v
}

function Invoke-Gh {
  param([string[]]$ArgList)
  $stamp = [guid]::NewGuid().ToString('N')
  $outFile = Join-Path $script:ScratchDir ("gh-{0}.out" -f $stamp)
  $errFile = Join-Path $script:ScratchDir ("gh-{0}.err" -f $stamp)
  Write-SyncLog ('gh {0}' -f ($ArgList -join ' '))
  $proc = Start-LocalProcess -File 'gh' -ArgumentList $ArgList -WorkingDirectory $script:RepoFull `
    -OutFile $outFile -ErrFile $errFile
  if (-not $proc.WaitForExit(120000)) {
    try { $proc.Kill() } catch { $null = $_ }
    return 'gh timed out after 120s'
  }
  $text = ''
  if (Test-Path -LiteralPath $outFile) { $text += [System.IO.File]::ReadAllText($outFile) }
  if (Test-Path -LiteralPath $errFile) { $text += [System.IO.File]::ReadAllText($errFile) }
  $text = [regex]::Replace($text, 'ghp_[A-Za-z0-9]+|gho_[A-Za-z0-9]+|github_pat_[A-Za-z0-9_]+', '[redacted]')
  $text = [regex]::Replace($text, 'Token:.*', 'Token: [redacted]')
  return $text.TrimEnd()
}

function Invoke-PythonChecks {
  param([string]$Kind)
  if (-not $script:Py) { return 1 }
  $pyCmd = $script:Py
  $prefix = @()
  if ($script:Py -eq 'py -3') { $pyCmd = 'py'; $prefix = @('-3') }
  $bundles = @{
    'check' = @(
      @('-B', 'papers/suite/tools/lint_text.py', '--repo', '--quiet'),
      @('-B', 'papers/suite/tools/check_numbers.py'),
      @('-B', 'papers/suite/tools/check_constants.py'),
      @('-B', 'papers/suite/tools/check_cyclic_scope.py'),
      @('-B', 'grok-dossier/tools/no_sorry_gate.py'),
      @('-B', 'grok-dossier/lean-coverage/lean_coverage.py'),
      @('-B', 'scripts/novelty_gate.py'),
      @('-B', 'scripts/check_front_door.py'),
      @('-B', 'scripts/repo_map.py', '--check'),
      @('-B', 'scripts/lean_index.py')
    )
    'test' = @(
      @('-m', 'unittest', 'discover', '-s', 'lab/tests', '-v')
    )
    'certs' = @(
      @('-B', 'grok-dossier/certs/inventory.py', '--check'),
      @('-B', 'grok-dossier/certs/verify_sa_certs.py')
    )
  }
  foreach ($cmdArgs in $bundles[$Kind]) {
    $rc = Invoke-Logged -File $pyCmd -ArgList ($prefix + $cmdArgs)
    if ($rc -ne 0) { return $rc }
  }
  if ($Kind -eq 'check') {
    $rc = Invoke-Logged -File 'git' -ArgList @('-c', 'core.fsmonitor=false', '-c', 'core.preloadIndex=true', 'diff', '--exit-code', '--', 'docs/LEAN_INDEX.md', 'docs/LEAN_FENCE.tsv')
    if ($rc -ne 0) { return $rc }
  }
  return 0
}
if ($GitTimeoutSec -lt 15) { throw '-GitTimeoutSec must be at least 15 seconds' }
if ($Release) { $Release = Get-ReleaseTag -Value $Release }

try {
  $script:RepoFull = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($RepoPath)
} catch {
  $script:RepoFull = $RepoPath
}

if (-not (Test-Path -LiteralPath $script:RepoFull -PathType Container)) {
  Write-Host ('RepoPath does not exist: {0}' -f $script:RepoFull) -ForegroundColor Red
  Write-Host 'Pass -RepoPath to the local clone of 0thernes/erdos-142-atlas.'
  exit 2
}
if (-not (Test-Path -LiteralPath (Join-Path $script:RepoFull '.git'))) {
  Write-Host ('Not a git checkout: {0}' -f $script:RepoFull) -ForegroundColor Red
  exit 2
}

$script:LogDir = Join-Path $script:RepoFull '.tmp\local-sync'
if (-not (Test-Path -LiteralPath $script:LogDir)) {
  New-Item -ItemType Directory -Path $script:LogDir -Force | Out-Null
}
# Start-Process resolves -RedirectStandardOutput with wildcard rules and the Z:
# checkout path contains [ and ], so the per-command capture files go to a scratch
# directory outside the repository. The summary log stays under .tmp/local-sync.
$script:ScratchDir = Join-Path $env:TEMP 'erdos142-local-sync'
if (-not (Test-Path -LiteralPath $script:ScratchDir)) {
  New-Item -ItemType Directory -Path $script:ScratchDir -Force | Out-Null
}
$stampFile = (Get-PacificStamp) -replace '[: ]', '-' -replace 'US-Pacific', 'PT'
$script:LogPath = Join-Path $script:LogDir ('local-sync-{0}.log' -f $stampFile)
Write-SyncLog ('local-sync start; repo={0} dryRun={1} lean={2} certs={3} release={4}' -f $script:RepoFull, [bool]$DryRun, [bool]$Lean, [bool]$Certs, $Release) 'White'
$script:OrigLocation = Get-Location
Set-Location -LiteralPath $script:RepoFull

try {

# ---------- preflight ----------
$pre = @()
if (Test-Cmd 'git') {
  $ver = Invoke-GitOk -GitArgs @('--version') -TimeoutSec 30
  $pre += $ver
} else {
  Add-Step 'Preflight' 'FAIL' 'git is not on PATH'
  Show-Summary
  exit 2
}
if (Test-Cmd 'gh') {
  $authOut = Join-Path $script:ScratchDir 'gh-auth.out'
  $authErr = Join-Path $script:ScratchDir 'gh-auth.err'
  $auth = Start-LocalProcess -File 'gh' -ArgumentList @('auth', 'status') -WorkingDirectory $script:RepoFull `
    -OutFile $authOut -ErrFile $authErr
  $auth.WaitForExit()
  $authText = ''
  foreach ($f in @($authOut, $authErr)) {
    if (Test-Path -LiteralPath $f) { $authText += [System.IO.File]::ReadAllText($f) }
  }
  $authText = [regex]::Replace($authText, 'ghp_[A-Za-z0-9]+|gho_[A-Za-z0-9]+|github_pat_[A-Za-z0-9_]+', '[redacted]')
  $authText = [regex]::Replace($authText, 'Token:.*', 'Token: [redacted]')
  if ($authText) { Write-SyncLog $authText.TrimEnd() }
  if ($auth.ExitCode -eq 0) { $pre += 'gh auth ok' } else {
    Add-Step 'Preflight' 'FAIL' 'gh is not logged in (gh auth status failed). Log in with the GitHub CLI on this machine and retry.'
    Show-Summary
    exit 2
  }
} else {
  Add-Step 'Preflight' 'FAIL' 'gh is not on PATH'
  Show-Summary
  exit 2
}

$script:Py = Resolve-Python
if ($script:Py) { $pre += ('python={0}' -f $script:Py) }
elseif ($DryRun) { $pre += 'python missing (ok for -DryRun)' }
else {
  Add-Step 'Preflight' 'FAIL' 'Python is not on PATH (python, python3, or py -3). Needed for the local CI checks.'
  Show-Summary
  exit 2
}

$HasJust = Test-Cmd 'just'
if ($HasJust) { $pre += 'just ok' } else { $pre += 'just missing (will use Python checks)' }

$HasElan = Test-Cmd 'elan'
$HasLake = Test-Cmd 'lake'
if ($HasElan) { $pre += 'elan ok' } else { $pre += 'elan missing (optional)' }
if ($HasLake) { $pre += 'lake ok' } else { $pre += 'lake missing (optional)' }
if ($Lean -and -not $HasLake -and -not $HasJust -and -not $HasElan) {
  Add-Step 'Preflight' 'WARN' '-Lean was requested but elan/lake/just were not found'
}

$free = Get-FreeRamBytes
$pre += ('free RAM {0}' -f (Format-Bytes $free))
Add-Step 'Preflight' 'PASS' ($pre -join '; ')

# ---------- git sync ----------
$branch = Invoke-GitOk -GitArgs @('rev-parse', '--abbrev-ref', 'HEAD') -TimeoutSec 60
if ($branch -ne 'main') {
  Add-Step 'Branch' 'FAIL' ('checked out {0}, not main. This script only syncs main.  git checkout main  and retry.' -f $branch)
  Show-Summary
  exit 1
}

$dirty = Invoke-GitOk -GitArgs @('status', '--porcelain') -TimeoutSec 90
if ($DryRun) {
  if ($dirty) { Add-Step 'Stash' 'SKIP' ('-DryRun: would stash {0} dirty path(s)' -f @($dirty -split "`n").Count) }
  else { Add-Step 'Stash' 'SKIP' '-DryRun: working tree is clean' }
  Add-Step 'Fetch' 'SKIP' '-DryRun: would git fetch origin'
  Add-Step 'Pull' 'SKIP' '-DryRun: would git pull --ff-only origin main (stop if diverged)'
  Add-Step 'Push' 'SKIP' '-DryRun: would git push origin main if this checkout is ahead'
} else {
  if ($dirty) {
    $msg = 'local-sync auto-stash {0}' -f (Get-PacificStamp)
    Invoke-GitOk -GitArgs @('stash', 'push', '-u', '-m', $msg) -TimeoutSec 120 | Out-Null
    $script:StashRef = (Invoke-GitOk -GitArgs @('stash', 'list', '--format=%gd', '-n', '1') -TimeoutSec 30)
    if (-not $script:StashRef) { $script:StashRef = 'stash@{0}' }
    Add-Step 'Stash' 'PASS' ('saved as {0}' -f $script:StashRef)
  } else {
    Add-Step 'Stash' 'SKIP' 'working tree is clean'
  }

  try {
    Invoke-GitOk -GitArgs @('fetch', 'origin') | Out-Null
    Add-Step 'Fetch' 'PASS' 'fetched origin'
    $head = Invoke-GitOk -GitArgs @('rev-parse', 'HEAD') -TimeoutSec 30
    $remote = Invoke-GitOk -GitArgs @('rev-parse', 'origin/main') -TimeoutSec 30
    $base = Invoke-GitOk -GitArgs @('merge-base', 'HEAD', 'origin/main') -TimeoutSec 30
    if ($head -eq $remote) {
      Add-Step 'Pull' 'SKIP' ('already up to date at {0}' -f $head.Substring(0, 7))
      Add-Step 'Push' 'SKIP' 'no local commits to push'
    } elseif ($head -eq $base) {
      Invoke-GitOk -GitArgs @('pull', '--ff-only', 'origin', 'main') | Out-Null
      $newHead = Invoke-GitOk -GitArgs @('rev-parse', 'HEAD') -TimeoutSec 30
      Add-Step 'Pull' 'PASS' ('fast-forward {0} -> {1}' -f $head.Substring(0, 7), $newHead.Substring(0, 7))
      Add-Step 'Push' 'SKIP' 'no local commits to push'
    } elseif ($remote -eq $base) {
      Add-Step 'Pull' 'SKIP' 'ahead of origin/main'
      Invoke-GitOk -GitArgs @('push', 'origin', 'main') | Out-Null
      Add-Step 'Push' 'PASS' ('pushed local commits; HEAD {0}' -f $head.Substring(0, 7))
    } else {
      Add-Step 'Pull' 'FAIL' ('local main and origin/main have diverged (HEAD {0}, origin/main {1}, merge-base {2}). This script never rebases and never force-pushes. Inspect with: git log --oneline --left-right HEAD...origin/main. To keep the remote and park local commits, run git format-patch origin/main --stdout > $env:TEMP\local-main.patch and then discuss before resetting. To keep local commits, do not reset; integrate by hand. Do not use --force.' -f $head.Substring(0, 7), $remote.Substring(0, 7), $base.Substring(0, 7))
      Restore-StashIfAny
      Show-Summary
      exit 1
    }
  } catch {
    Add-Step 'Git' 'FAIL' $_.Exception.Message
    Restore-StashIfAny
    Show-Summary
    exit 1
  }
}

# ---------- local checks ----------
if ($DryRun) {
  if ($HasJust) { Add-Step 'Checks' 'SKIP' '-DryRun: would run just ci-local' }
  else { Add-Step 'Checks' 'SKIP' '-DryRun: would run the Python check/test suite (just is missing)' }
  $script:ChecksPassed = $false
} else {
  $rc = 1
  if ($HasJust) {
    $justArgs = @()
    if ($script:Py -and $script:Py -ne 'python') { $justArgs += ('py={0}' -f $script:Py) }
    $justArgs += 'ci-local'
    $rc = Invoke-Logged -File 'just' -ArgList $justArgs
  } else {
    Write-SyncLog 'just not found; running the Python equivalent of just ci-local (check + test; lean-core only if elan is present)'
    $rc = Invoke-PythonChecks -Kind 'check'
    if ($rc -eq 0) { $rc = Invoke-PythonChecks -Kind 'test' }
    if ($rc -eq 0 -and (Test-Path -LiteralPath (Join-Path $script:RepoFull 'grok-dossier/lean-core/run.sh'))) {
      if ((Test-Cmd 'bash') -and $HasElan) {
        $rc = Invoke-Logged -File 'bash' -ArgList @('grok-dossier/lean-core/run.sh')
      } else {
        Write-SyncLog 'Skipping lean-core: bash or elan not found'
      }
    }
  }
  if ($rc -eq 0) {
    $script:ChecksPassed = $true
    Add-Step 'Checks' 'PASS' $(if ($HasJust) { 'just ci-local' } else { 'Python check + test (just missing)' })
  } else {
    $script:ChecksPassed = $false
    Add-Step 'Checks' 'FAIL' ('local CI equivalent exited {0}' -f $rc)
  }
}

if ($Lean) {
  if ($DryRun) {
    Add-Step 'Lean' 'SKIP' '-DryRun: would run just lean-mathlib and, if 14 GiB free, compile GrokMaxCardEnumTable'
  } elseif (-not $HasJust -and -not (Test-Path -LiteralPath (Join-Path $script:RepoFull 'grok-dossier/lean-ci/run_all.sh'))) {
    Add-Step 'Lean' 'FAIL' 'lean-mathlib entry point is missing'
  } else {
    $rc = 1
    if ($HasJust) {
      $justArgs = @()
      if ($script:Py -and $script:Py -ne 'python') { $justArgs += ('py={0}' -f $script:Py) }
      $justArgs += 'lean-mathlib'
      $rc = Invoke-Logged -File 'just' -ArgList $justArgs
    } else {
      $rc = Invoke-Logged -File 'bash' -ArgList @('grok-dossier/lean-ci/run_all.sh', '.')
    }
    if ($rc -ne 0) {
      Add-Step 'Lean' 'FAIL' ('lean-mathlib exited {0}' -f $rc)
    } else {
      $free2 = Get-FreeRamBytes
      $table = Join-Path $script:RepoFull 'grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable.lean'
      $ciDir = Join-Path $script:RepoFull 'grok-dossier/lean-ci'
      if (-not (Test-Path -LiteralPath $table)) {
        Add-Step 'Lean' 'WARN' 'lean-mathlib passed, but GrokMaxCardEnumTable.lean was not found'
      } elseif ($free2 -ge 0 -and $free2 -lt $MinTableBytes) {
        Add-Step 'Lean table' 'SKIP' ('lean-mathlib passed; table compile skipped (need 14 GiB free, have {0}). Default CI also omits this file; peak RSS was about 12 GiB.' -f (Format-Bytes $free2))
        Add-Step 'Lean' 'PASS' 'lean-mathlib'
      } else {
        $work = Join-Path $ciDir 'work'
        if (-not (Test-Path -LiteralPath $work)) { New-Item -ItemType Directory -Path $work -Force | Out-Null }
        Copy-Item -LiteralPath $table -Destination (Join-Path $work 'GrokMaxCardEnumTable.lean') -Force
        $shCmd = 'LEAN_PATH="$LEAN_PATH:work" lean -o work/GrokMaxCardEnumTable.olean work/GrokMaxCardEnumTable.lean'
        $rc2 = 1
        if (Test-Cmd 'lake') {
          $rc2 = Invoke-Logged -File 'lake' -ArgList @('env', 'sh', '-c', $shCmd) -WorkingDirectory $ciDir
        } elseif (Test-Cmd 'bash') {
          $rc2 = Invoke-Logged -File 'bash' -ArgList @('-lc', 'lake env sh -c "$1"', '_', $shCmd) -WorkingDirectory $ciDir
        } else {
          Add-Step 'Lean table' 'SKIP' 'lean-mathlib passed, but lake/bash is not on PATH to compile GrokMaxCardEnumTable'
          $rc2 = 0
        }
        if ($rc2 -eq 0) { Add-Step 'Lean' 'PASS' ('lean-mathlib + GrokMaxCardEnumTable (free RAM {0})' -f (Format-Bytes $free2)) }
        else { Add-Step 'Lean' 'FAIL' ('GrokMaxCardEnumTable compile exited {0}' -f $rc2) }
      }
    }
  }
} else {
  Add-Step 'Lean' 'SKIP' 'pass -Lean to run lean-mathlib and the 12 GiB table theorem'
}

if ($Certs) {
  if ($DryRun) { Add-Step 'Certs' 'SKIP' '-DryRun: would run just certs' }
  elseif ($HasJust) {
    $justArgs = @()
    if ($script:Py -and $script:Py -ne 'python') { $justArgs += ('py={0}' -f $script:Py) }
    $justArgs += 'certs'
    $rc = Invoke-Logged -File 'just' -ArgList $justArgs
    if ($rc -eq 0) { Add-Step 'Certs' 'PASS' 'just certs' } else { Add-Step 'Certs' 'FAIL' ('just certs exited {0}' -f $rc) }
  } else {
    $rc = Invoke-PythonChecks -Kind 'certs'
    if ($rc -eq 0) { Add-Step 'Certs' 'PASS' 'inventory.py --check + verify_sa_certs.py' } else { Add-Step 'Certs' 'FAIL' ('certificate checks exited {0}' -f $rc) }
  }
} else {
  Add-Step 'Certs' 'SKIP' 'pass -Certs to run the certificate inventory'
}

# ---------- GitHub read-only status ----------
Write-Host ''
Write-Host '---- gh run list (main) ----'
$runs = Invoke-Gh @('run', 'list', '--branch', 'main', '--limit', '12')
Write-Host $runs
Write-SyncLog $runs

Write-Host ''
Write-Host '---- latest release ----'
$relJson = Invoke-Gh @('release', 'view', '--json', 'tagName,url,publishedAt,targetCommitish,name')
$rel = $relJson
try {
  $relObj = $relJson | ConvertFrom-Json
  $rel = ('{0} {1} {2} target={3} published={4}' -f $relObj.name, $relObj.tagName, $relObj.url, $relObj.targetCommitish, $relObj.publishedAt)
} catch { }
Write-Host $rel
Write-SyncLog $rel

Write-Host ''
Write-Host '---- repository About ----'
$aboutJson = Invoke-Gh @('repo', 'view', '--json', 'description,homepageUrl,url,repositoryTopics')
$about = $aboutJson
try {
  $aboutObj = $aboutJson | ConvertFrom-Json
  $topicNames = @($aboutObj.repositoryTopics | ForEach-Object { $_.name }) -join ','
  $about = ("url: {0}`nhomepage: {1}`ndescription: {2}`ntopics: {3}" -f $aboutObj.url, $aboutObj.homepageUrl, $aboutObj.description, $topicNames)
} catch { }
Write-Host $about
Write-SyncLog $about
Add-Step 'GitHub status' 'PASS' 'ran gh run list, latest release, and About (read-only)'

# ---------- optional release ----------
if (-not $Release) {
  Add-Step 'Release' 'SKIP' 'pass -Release vX.Y.Z to publish an existing tag after checks pass'
} elseif ($DryRun) {
  Add-Step 'Release' 'SKIP' ('-DryRun: would create GitHub release {0} with the five PDFs + SHA256SUMS if checks passed and the tag already exists' -f $Release)
} elseif (-not $script:ChecksPassed) {
  Add-Step 'Release' 'FAIL' ('refusing to create {0}: local checks did not pass' -f $Release)
} elseif ($script:Failed) {
  Add-Step 'Release' 'FAIL' ('refusing to create {0}: an earlier required step failed' -f $Release)
} else {
  $existing = Invoke-Gh @('release', 'view', $Release, '--json', 'url', '--jq', '.url')
  if ($existing -and $existing -match 'https://') {
    Add-Step 'Release' 'SKIP' ('{0} already exists ({1}); leaving it unchanged' -f $Release, $existing)
  } else {
    $tagProbe = Invoke-GitTimed -GitArgs @('ls-remote', '--exit-code', '--tags', 'origin', ('refs/tags/{0}' -f $Release)) -TimeoutSec 60
    if ($tagProbe.ExitCode -ne 0) {
      Add-Step 'Release' 'FAIL' ('tag {0} is not on origin. Create and push an annotated tag first, then rerun: git tag -a {0} <sha> ; git push origin {0}. This script will not create or move tags.' -f $Release)
    } else {
      $missing = @()
      foreach ($relPath in $PaperPdfs) {
        if (-not (Test-Path -LiteralPath (Join-Path $script:RepoFull $relPath))) { $missing += $relPath }
      }
      if ($missing.Count -gt 0) {
        Add-Step 'Release' 'FAIL' ('missing PDF(s): {0}' -f ($missing -join ', '))
      } else {
        $sums = Join-Path $script:LogDir 'SHA256SUMS'
        $hashLines = New-Object System.Collections.Generic.List[string]
        foreach ($relPath in $PaperPdfs) {
          $hash = (Get-FileHash -LiteralPath (Join-Path $script:RepoFull $relPath) -Algorithm SHA256).Hash.ToLower()
          $hashLines.Add(('{0}  {1}' -f $hash, [System.IO.Path]::GetFileName($relPath)))
        }
        [System.IO.File]::WriteAllLines($sums, $hashLines)
        $notes = Join-Path $script:LogDir 'release-notes.md'
        $headNow = Invoke-GitOk -GitArgs @('rev-parse', 'HEAD') -TimeoutSec 30
        $noteText = @(
          ('Release {0} created by scripts/local-sync.ps1.' -f $Release),
          '',
          ('HEAD at creation: {0}' -f $headNow),
          'Assets: the five paper PDFs and SHA256SUMS.',
          'This script does not move tags and does not force-push.'
        )
        [System.IO.File]::WriteAllLines($notes, $noteText)
        $ghArgs = @('release', 'create', $Release, '--title', ('Erdos #142 atlas {0}' -f $Release.TrimStart('v')), '--notes-file', $notes)
        foreach ($relPath in $PaperPdfs) { $ghArgs += (Join-Path $script:RepoFull $relPath) }
        $ghArgs += $sums
        $out = Invoke-Gh $ghArgs
        Write-Host $out
        Write-SyncLog $out
        if ($out -match 'https://github.com/.+/releases/tag/') {
          Add-Step 'Release' 'PASS' $out
        } else {
          Add-Step 'Release' 'FAIL' ('gh release create did not return a release URL:{0}{1}' -f [Environment]::NewLine, $out)
        }
      }
    }
  }
}

Restore-StashIfAny
Show-Summary
if ($script:Failed) { exit 1 } else { exit 0 }

} finally {
  if ($script:OrigLocation) { Set-Location -LiteralPath $script:OrigLocation.Path }
}
