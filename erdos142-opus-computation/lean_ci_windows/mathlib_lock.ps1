# Machine-wide mutex for Mathlib-importing Lean processes (dot-source this file).
# One `import Mathlib` takes about 5-6 GB of commit memory on this machine, and free commit
# memory is often only about 13 GB, so two or three at once end in std::bad_alloc.
$script:MathlibLock = Join-Path $PSScriptRoot 'MATHLIB.LOCK'

function Enter-MathlibLock {
  param([string] $Owner = "pid $PID", [int] $StaleMinutes = 30, [int] $PollSeconds = 15)
  while ($true) {
    try {
      $fs = [IO.File]::Open($script:MathlibLock, [IO.FileMode]::CreateNew, [IO.FileAccess]::Write, [IO.FileShare]::None)
      $w = [IO.StreamWriter]::new($fs)
      $w.WriteLine("$Owner $(Get-Date -Format o)")
      $w.Close()
      return
    } catch [IO.IOException] {
      $item = Get-Item -LiteralPath $script:MathlibLock -ErrorAction SilentlyContinue
      if ($item -and ((Get-Date) - $item.LastWriteTime).TotalMinutes -gt $StaleMinutes) {
        Remove-Item -LiteralPath $script:MathlibLock -Force -ErrorAction SilentlyContinue
        continue
      }
      Start-Sleep -Seconds $PollSeconds
    }
  }
}

function Exit-MathlibLock {
  Remove-Item -LiteralPath $script:MathlibLock -Force -ErrorAction SilentlyContinue
}

function Wait-FreeCommit {
  # Waits until free virtual (commit) memory is at least $MinGB, up to $MaxMinutes; returns the GB seen.
  param([double] $MinGB = 7, [int] $MaxMinutes = 10)
  $deadline = (Get-Date).AddMinutes($MaxMinutes)
  while ($true) {
    $gb = (Get-CimInstance Win32_OperatingSystem).FreeVirtualMemory / 1MB
    if ($gb -ge $MinGB -or (Get-Date) -gt $deadline) { return [Math]::Round($gb, 1) }
    Start-Sleep -Seconds 20
  }
}
