# stdin carries a single launch request, written only after assignment to the job.
$ErrorActionPreference = 'Stop'
[Console]::InputEncoding = [Text.UTF8Encoding]::new($false)
$request = [Console]::ReadLine()
if (-not $request) { exit 3 }
$spec = $request | ConvertFrom-Json
$info = [Diagnostics.ProcessStartInfo]::new($spec.Exe)
$info.UseShellExecute = $false
$info.CreateNoWindow = $true
$info.RedirectStandardOutput = $true
$info.RedirectStandardError = $true
foreach ($arg in $spec.Arguments) { $info.ArgumentList.Add($arg) }
$child = [Diagnostics.Process]::Start($info)
try {
  $stdout = $child.StandardOutput.BaseStream.CopyToAsync([Console]::OpenStandardOutput())
  $stderr = $child.StandardError.BaseStream.CopyToAsync([Console]::OpenStandardError())
  $child.WaitForExit()
  [Threading.Tasks.Task]::WaitAll(@($stdout, $stderr))
  exit $child.ExitCode
} finally { $child.Dispose() }
