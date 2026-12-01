# Windows Job Object bindings recovered from the December 1 Opus 5.5 replay.
if (-not ('JobCap' -as [type])) {
Add-Type -TypeDefinition @'
using System;
using System.Runtime.InteropServices;
public static class JobCap {
  [StructLayout(LayoutKind.Sequential)]
  public struct BASIC { public long PerProcessUserTimeLimit; public long PerJobUserTimeLimit; public uint LimitFlags; public UIntPtr MinimumWorkingSetSize; public UIntPtr MaximumWorkingSetSize; public uint ActiveProcessLimit; public UIntPtr Affinity; public uint PriorityClass; public uint SchedulingClass; }
  [StructLayout(LayoutKind.Sequential)]
  public struct IOC { public ulong R, W, O, RB, WB, OB; }
  [StructLayout(LayoutKind.Sequential)]
  public struct EXT { public BASIC Basic; public IOC Io; public UIntPtr ProcessMemoryLimit; public UIntPtr JobMemoryLimit; public UIntPtr PeakProcessMemoryUsed; public UIntPtr PeakJobMemoryUsed; }
  [DllImport("kernel32.dll", SetLastError=true, CharSet=CharSet.Unicode)] static extern IntPtr CreateJobObjectW(IntPtr attrs, string name);
  [DllImport("kernel32.dll", SetLastError=true)] static extern bool SetInformationJobObject(IntPtr job, int cls, ref EXT info, uint len);
  [DllImport("kernel32.dll", SetLastError=true)] static extern bool QueryInformationJobObject(IntPtr job, int cls, ref EXT info, uint len, IntPtr retLen);
  [DllImport("kernel32.dll", SetLastError=true)] static extern bool AssignProcessToJobObject(IntPtr job, IntPtr proc);
  [DllImport("kernel32.dll", SetLastError=true)] static extern bool CloseHandle(IntPtr h);
  // JOB_OBJECT_LIMIT_PROCESS_MEMORY | JOB_OBJECT_LIMIT_JOB_MEMORY | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
  public static IntPtr Create(ulong bytes) {
    IntPtr job = CreateJobObjectW(IntPtr.Zero, null);
    if (job == IntPtr.Zero) throw new Exception("CreateJobObject failed: " + Marshal.GetLastWin32Error());
    EXT info = new EXT();
    info.Basic.LimitFlags = 0x100 | 0x200 | 0x2000;
    info.ProcessMemoryLimit = new UIntPtr(bytes);
    info.JobMemoryLimit = new UIntPtr(bytes);
    if (!SetInformationJobObject(job, 9, ref info, (uint)Marshal.SizeOf(typeof(EXT)))) { int e = Marshal.GetLastWin32Error(); CloseHandle(job); throw new System.ComponentModel.Win32Exception(e); }
    return job;
  }
  public static void Assign(IntPtr job, IntPtr proc) {
    if (!AssignProcessToJobObject(job, proc)) throw new Exception("AssignProcessToJobObject failed: " + Marshal.GetLastWin32Error());
  }
  public static ulong PeakJob(IntPtr job) {
    EXT info = new EXT();
    if (!QueryInformationJobObject(job, 9, ref info, (uint)Marshal.SizeOf(typeof(EXT)), IntPtr.Zero)) throw new System.ComponentModel.Win32Exception();
    return info.PeakJobMemoryUsed.ToUInt64();
  }
  public static void Close(IntPtr job) { CloseHandle(job); }
}
'@
}

# Shared across worktrees for this Windows account. The open handles are the
# reservations. Process exit or termination releases them without stale-file guesses.
$script:SlotDirectory = Join-Path ([Environment]::GetFolderPath('LocalApplicationData')) 'Erdos142\LeanReplay'

function Get-FreeCommitGB {
  $memory = Get-CimInstance Win32_PerfFormattedData_PerfOS_Memory -Property CommitLimit,CommittedBytes
  return (([double]$memory.CommitLimit - [double]$memory.CommittedBytes) / 1GB)
}

function Enter-CappedSlot {
  param([double] $MaxGB, [double] $MinGB, [double] $HeadroomGB = 5,
        [int] $WaitMinutes = 30, [string] $Owner = 'job')
  if (-not ($MinGB -gt 0 -and $MaxGB -ge $MinGB -and [double]::IsFinite($MaxGB)) -or
      -not ($HeadroomGB -ge 1 -and [double]::IsFinite($HeadroomGB)) -or $WaitMinutes -lt 0) {
    throw 'Require 0 < MinGB <= MaxGB, at least 1 GiB headroom and a nonnegative wait.'
  }
  [void][IO.Directory]::CreateDirectory($script:SlotDirectory)
  $deadline = [DateTime]::UtcNow.AddMinutes($WaitMinutes)
  do {
    $gate = $null
    $freeSlots = @()
    try {
      try {
        $gate = [IO.File]::Open((Join-Path $script:SlotDirectory 'reservation.lock'), 'OpenOrCreate', 'ReadWrite', 'None')
      } catch [IO.IOException] { }
      if ($gate) {
        $reserved = 0.0
        foreach ($index in 1..2) {
          $path = Join-Path $script:SlotDirectory "slot$index"
          try {
            $freeSlots += [IO.File]::Open($path,'OpenOrCreate','ReadWrite','Read')
          } catch [IO.IOException] {
            # The owner permits readers, who must in turn share its write access.
            $reader = [IO.StreamReader]::new([IO.File]::Open($path,'Open','Read','ReadWrite'))
            try { $reserved += [double]::Parse($reader.ReadToEnd(), [cultureinfo]::InvariantCulture) }
            finally { $reader.Dispose() }
          }
        }
        if ($freeSlots.Count) {
          $free = Get-FreeCommitGB
          $cap = [Math]::Min($MaxGB, $free - $HeadroomGB - $reserved)
          if ($cap -ge $MinGB) {
            $slot = $freeSlots[0]
            $bytes = [Text.Encoding]::ASCII.GetBytes($cap.ToString('R', [cultureinfo]::InvariantCulture))
            $slot.SetLength(0)
            $slot.Write($bytes,0,$bytes.Length)
            $slot.Flush()
            $freeSlots = @($freeSlots | Select-Object -Skip 1)
            return [pscustomobject]@{Handle=$slot; CapGB=$cap; FreeGB=$free}
          }
        }
      }
    } finally {
      foreach ($unused in $freeSlots) { $unused.Dispose() }
      if ($gate) { $gate.Dispose() }
    }
    if ([DateTime]::UtcNow -ge $deadline) { return $null }
    Start-Sleep -Seconds 1
  } while ($true)
}

function Exit-CappedSlot($slot) { if ($slot) { $slot.Handle.Dispose() } }

function Invoke-CappedProcess {
  param([string] $Exe, [string[]] $Arguments, [string] $WorkDir, [string] $LogFile, [double] $CapGB)
  $command = (Get-Command $Exe -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
  $info = [Diagnostics.ProcessStartInfo]::new((Join-Path $PSHOME 'pwsh.exe'))
  foreach ($arg in @('-NoProfile','-NoLogo','-NonInteractive','-File',(Join-Path $PSScriptRoot 'capped_worker.ps1'))) {
    $info.ArgumentList.Add($arg)
  }
  $info.WorkingDirectory = $WorkDir
  $info.UseShellExecute = $false
  $info.CreateNoWindow = $true
  $info.RedirectStandardInput = $true
  $info.RedirectStandardOutput = $true
  $info.RedirectStandardError = $true
  $info.StandardInputEncoding = [Text.UTF8Encoding]::new($false)
  $job = [JobCap]::Create([uint64][Math]::Floor($CapGB * 1GB))
  $process = $null
  $stream = $null
  $timer = [Diagnostics.Stopwatch]::StartNew()
  try {
    $stream = [IO.Stream]::Synchronized([IO.File]::Create($LogFile))
    $process = [Diagnostics.Process]::Start($info)
    # Only the small worker can start before assignment. It blocks on stdin
    # until the cap covers the entire process tree. EOF cancels the launch.
    [JobCap]::Assign($job, $process.Handle)
    $stdout = $process.StandardOutput.BaseStream.CopyToAsync($stream)
    $stderr = $process.StandardError.BaseStream.CopyToAsync($stream)
    $spec = @{Exe=$command; Arguments=@($Arguments)} | ConvertTo-Json -Compress
    $process.StandardInput.WriteLine($spec)
    $process.StandardInput.Close()
    $process.WaitForExit()
    $rc = $process.ExitCode
    $peak = [JobCap]::PeakJob($job) / 1GB
    [JobCap]::Close($job)
    $job = [IntPtr]::Zero
    [Threading.Tasks.Task]::WaitAll(@($stdout,$stderr))
    [pscustomobject]@{ExitCode=$rc; PeakGB=[Math]::Round($peak,3); CapGB=$CapGB;
      Seconds=[Math]::Round($timer.Elapsed.TotalSeconds,1); HitCap=($peak -ge 0.97*$CapGB)}
  } finally {
    if ($process) { $process.StandardInput.Close() }
    if ($job -ne [IntPtr]::Zero) { [JobCap]::Close($job) }
    if ($process) { $process.Dispose() }
    if ($stream) { $stream.Dispose() }
  }
}
