<#
.SYNOPSIS
Parallel sharded Lean 4.36.0 certificate verifier for limb census outputs.

.DESCRIPTION
Streams certs (`T`/`C`/`N`), confluence links, and divergence routes (`H`/`R`) in
bounded line batches across parallel `limb_verify.exe` worker processes, enforcing
strict global ascending LID order (`prev < lid < Limit`) across chunk boundaries for
`certs` and `routes` and cleaning up all temporary chunk files on exit.
#>
[CmdletBinding()]
param(
    [string]$CertFile,
    [string]$LinksFile,
    [string]$RoutesFile,
    [Parameter(Mandatory = $true)]
    [long]$Limit,
    [int]$ChunkLines = 50000,
    [int]$Workers = 8,
    [string]$Verifier = "target\lean\limb_verify.exe"
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

if ($Limit -le 0) {
    throw "Limit must be positive (got $Limit)."
}
if ($ChunkLines -le 0) {
    throw "ChunkLines must be positive (got $ChunkLines)."
}
if ($Workers -le 0) {
    throw "Workers must be positive (got $Workers)."
}
if ([string]::IsNullOrWhiteSpace($CertFile) -and [string]::IsNullOrWhiteSpace($LinksFile) -and [string]::IsNullOrWhiteSpace($RoutesFile)) {
    throw "Specify at least one of -CertFile, -LinksFile, or -RoutesFile."
}

$verifierPath = (Resolve-Path -LiteralPath $Verifier).Path
$tmpDir = Join-Path ([System.IO.Path]::GetTempPath()) ("limb_verify_" + [System.Guid]::NewGuid().ToString("N"))
[void][System.IO.Directory]::CreateDirectory($tmpDir)

$active = New-Object "System.Collections.Generic.List[object]"

function Stop-AllActive {
    foreach ($slot in $active) {
        try {
            if (-not $slot.Process.HasExited) {
                $slot.Process.Kill()
            }
        } catch {
        }
        try { $slot.Process.Dispose() } catch { }
    }
    $active.Clear()
}

function Start-VerifyWorker {
    param(
        [string]$ExePath,
        [string[]]$ArgList,
        [string]$ChunkPath,
        [string]$Label
    )
    $psi = New-Object System.Diagnostics.ProcessStartInfo
    $psi.FileName = $ExePath
    $quoted = foreach ($a in $ArgList) {
        if ($a -match '[\s"]') { '"' + ($a -replace '"', '\"') + '"' } else { $a }
    }
    $psi.Arguments = ($quoted -join ' ')
    $psi.UseShellExecute = $false
    $psi.CreateNoWindow = $true
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true

    $proc = New-Object System.Diagnostics.Process
    $proc.StartInfo = $psi
    if (-not $proc.Start()) {
        throw "Failed to launch verifier for $Label."
    }
    $outTask = $proc.StandardOutput.ReadToEndAsync()
    $errTask = $proc.StandardError.ReadToEndAsync()
    $active.Add([pscustomobject]@{
        Process   = $proc
        OutTask   = $outTask
        ErrTask   = $errTask
        ChunkPath = $ChunkPath
        Label     = $Label
    })
}

function Wait-Slot {
    param([bool]$DrainAll)
    while ($active.Count -gt 0 -and ($DrainAll -or $active.Count -ge $Workers)) {
        $doneIdx = -1
        while ($doneIdx -lt 0) {
            for ($i = 0; $i -lt $active.Count; $i++) {
                if ($active[$i].Process.HasExited) {
                    $doneIdx = $i
                    break
                }
            }
            if ($doneIdx -lt 0) {
                [System.Threading.Thread]::Sleep(15)
            }
        }
        $slot = $active[$doneIdx]
        $active.RemoveAt($doneIdx)
        $slot.Process.WaitForExit()
        $code = $slot.Process.ExitCode
        $stdout = $slot.OutTask.GetAwaiter().GetResult().Trim()
        $stderr = $slot.ErrTask.GetAwaiter().GetResult().Trim()
        $slot.Process.Dispose()
        if (Test-Path -LiteralPath $slot.ChunkPath) {
            Remove-Item -LiteralPath $slot.ChunkPath -Force -ErrorAction SilentlyContinue
        }
        if ($code -ne 0) {
            Stop-AllActive
            $detail = if ($stderr) { $stderr } elseif ($stdout) { $stdout } else { "exit code $code" }
            throw "Lean verification failed for $($slot.Label): $detail"
        }
    }
}

function Verify-CertsFile {
    param([string]$Path)
    $resolved = (Resolve-Path -LiteralPath $Path).Path
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $tables = New-Object "System.Collections.Generic.List[string]"
    $batch = New-Object "System.Collections.Generic.List[string]" $ChunkLines
    $prev = [long]-1
    $total = [long]0
    $chunkIdx = 0

    $reader = [System.IO.StreamReader]::new($resolved, [System.Text.Encoding]::ASCII)
    try {
        $firstCert = $null
        while ($null -ne ($line = $reader.ReadLine())) {
            if ($line.Length -eq 0) { continue }
            if ($line.StartsWith("T ")) {
                $tables.Add($line)
            } else {
                $firstCert = $line
                break
            }
        }
        if ($null -eq $firstCert) {
            Write-Host ("Lean certs verified: 0 entries in [0, {0}) ({1:F2}s)" -f $Limit, $sw.Elapsed.TotalSeconds)
            return
        }

        $pendingLine = $firstCert
        while ($null -ne $pendingLine) {
            if ($pendingLine.Length -gt 0) {
                $sp1 = $pendingLine.IndexOf(' ')
                if ($sp1 -lt 0) { throw "Malformed cert line: $pendingLine" }
                $kind = $pendingLine.Substring(0, $sp1)
                if ($kind -ne 'C' -and $kind -ne 'N') {
                    throw "Unexpected cert tag '$kind' (expected C or N): $pendingLine"
                }
                $sp2 = $pendingLine.IndexOf(' ', $sp1 + 1)
                if ($sp2 -lt 0) { throw "Malformed cert LID: $pendingLine" }
                $lid = [long]0
                if (-not [long]::TryParse($pendingLine.Substring($sp1 + 1, $sp2 - $sp1 - 1), [ref]$lid)) {
                    throw "Invalid cert LID: $pendingLine"
                }
                if ($lid -le $prev -or $lid -ge $Limit) {
                    throw "Out-of-order or out-of-range cert LID $lid (prev=$prev, limit=$Limit)"
                }
                $prev = $lid
                $batch.Add($pendingLine)
                if ($batch.Count -ge $ChunkLines) {
                    $chunkIdx++
                    $chunkPath = Join-Path $tmpDir ("certs_{0}.txt" -f $chunkIdx)
                    $writer = [System.IO.StreamWriter]::new($chunkPath, $false, [System.Text.Encoding]::ASCII)
                    $writer.NewLine = "`n"
                    try {
                        foreach ($t in $tables) { $writer.WriteLine($t) }
                        foreach ($r in $batch) { $writer.WriteLine($r) }
                    } finally {
                        $writer.Dispose()
                    }
                    $cnt = $batch.Count
                    $total += $cnt
                    $batch.Clear()
                    Wait-Slot -DrainAll $false
                    Start-VerifyWorker -ExePath $verifierPath -ArgList @("certs", $chunkPath, "$Limit", "$cnt") -ChunkPath $chunkPath -Label ("certs chunk #{0} ({1} lines)" -f $chunkIdx, $cnt)
                }
            }
            $pendingLine = $reader.ReadLine()
        }
    } finally {
        $reader.Dispose()
    }

    if ($batch.Count -gt 0) {
        $chunkIdx++
        $chunkPath = Join-Path $tmpDir ("certs_{0}.txt" -f $chunkIdx)
        $writer = [System.IO.StreamWriter]::new($chunkPath, $false, [System.Text.Encoding]::ASCII)
        $writer.NewLine = "`n"
        try {
            foreach ($t in $tables) { $writer.WriteLine($t) }
            foreach ($r in $batch) { $writer.WriteLine($r) }
        } finally {
            $writer.Dispose()
        }
        $cnt = $batch.Count
        $total += $cnt
        $batch.Clear()
        Wait-Slot -DrainAll $false
        Start-VerifyWorker -ExePath $verifierPath -ArgList @("certs", $chunkPath, "$Limit", "$cnt") -ChunkPath $chunkPath -Label ("certs chunk #{0} ({1} lines)" -f $chunkIdx, $cnt)
    }

    Wait-Slot -DrainAll $true
    Write-Host ("Lean certs verified: {0} entries across {1} chunks in [0, {2}) ({3:F2}s)" -f $total, $chunkIdx, $Limit, $sw.Elapsed.TotalSeconds)
}

function Verify-LinksFile {
    param([string]$Path)
    $resolved = (Resolve-Path -LiteralPath $Path).Path
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $batch = New-Object "System.Collections.Generic.List[string]" $ChunkLines
    $total = [long]0
    $chunkIdx = 0

    $reader = [System.IO.StreamReader]::new($resolved, [System.Text.Encoding]::ASCII)
    try {
        while ($null -ne ($line = $reader.ReadLine())) {
            if ($line.Length -eq 0) { continue }
            $parts = $line.Split(' ')
            $src = [long]0
            $dst = [long]0
            if ($parts.Length -ne 4 -or -not [long]::TryParse($parts[0], [ref]$src) -or -not [long]::TryParse($parts[1], [ref]$dst)) {
                throw "Malformed link line: $line"
            }
            if ($src -lt 0 -or $src -ge $Limit -or $dst -lt 0 -or $dst -ge $Limit -or $src -eq $dst) {
                throw "Out-of-range or self link: $line (limit=$Limit)"
            }
            $batch.Add($line)
            if ($batch.Count -ge $ChunkLines) {
                $chunkIdx++
                $chunkPath = Join-Path $tmpDir ("links_{0}.txt" -f $chunkIdx)
                $writer = [System.IO.StreamWriter]::new($chunkPath, $false, [System.Text.Encoding]::ASCII)
                $writer.NewLine = "`n"
                try {
                    foreach ($r in $batch) { $writer.WriteLine($r) }
                } finally {
                    $writer.Dispose()
                }
                $cnt = $batch.Count
                $total += $cnt
                $batch.Clear()
                Wait-Slot -DrainAll $false
                Start-VerifyWorker -ExePath $verifierPath -ArgList @("links", $chunkPath, "$cnt", "$Limit") -ChunkPath $chunkPath -Label ("links chunk #{0} ({1} lines)" -f $chunkIdx, $cnt)
            }
        }
    } finally {
        $reader.Dispose()
    }

    if ($batch.Count -gt 0) {
        $chunkIdx++
        $chunkPath = Join-Path $tmpDir ("links_{0}.txt" -f $chunkIdx)
        $writer = [System.IO.StreamWriter]::new($chunkPath, $false, [System.Text.Encoding]::ASCII)
        $writer.NewLine = "`n"
        try {
            foreach ($r in $batch) { $writer.WriteLine($r) }
        } finally {
            $writer.Dispose()
        }
        $cnt = $batch.Count
        $total += $cnt
        $batch.Clear()
        Wait-Slot -DrainAll $false
        Start-VerifyWorker -ExePath $verifierPath -ArgList @("links", $chunkPath, "$cnt", "$Limit") -ChunkPath $chunkPath -Label ("links chunk #{0} ({1} lines)" -f $chunkIdx, $cnt)
    }

    Wait-Slot -DrainAll $true
    Write-Host ("Lean links verified: {0} entries across {1} chunks in [0, {2}) ({3:F2}s)" -f $total, $chunkIdx, $Limit, $sw.Elapsed.TotalSeconds)
}

function Verify-RoutesFile {
    param([string]$Path)
    $resolved = (Resolve-Path -LiteralPath $Path).Path
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $batch = New-Object "System.Collections.Generic.List[string]" $ChunkLines
    $prev = [long]-1
    $total = [long]0
    $chunkIdx = 0

    $reader = [System.IO.StreamReader]::new($resolved, [System.Text.Encoding]::ASCII)
    try {
        while ($null -ne ($line = $reader.ReadLine())) {
            if ($line.Length -eq 0) { continue }
            $sp1 = $line.IndexOf(' ')
            if ($sp1 -lt 0) { throw "Malformed route line: $line" }
            $tag = $line.Substring(0, $sp1)
            if ($tag -ne 'H' -and $tag -ne 'R') {
                throw "Unexpected route tag '$tag' (expected H or R): $line"
            }
            $sp2 = $line.IndexOf(' ', $sp1 + 1)
            if ($sp2 -lt 0) { throw "Malformed route LID: $line" }
            $lid = [long]0
            if (-not [long]::TryParse($line.Substring($sp1 + 1, $sp2 - $sp1 - 1), [ref]$lid)) {
                throw "Invalid route LID: $line"
            }
            if ($lid -le $prev -or $lid -ge $Limit) {
                throw "Out-of-order or out-of-range route LID $lid (prev=$prev, limit=$Limit)"
            }
            $prev = $lid
            $batch.Add($line)
            if ($batch.Count -ge $ChunkLines) {
                $chunkIdx++
                $chunkPath = Join-Path $tmpDir ("routes_{0}.txt" -f $chunkIdx)
                $writer = [System.IO.StreamWriter]::new($chunkPath, $false, [System.Text.Encoding]::ASCII)
                $writer.NewLine = "`n"
                try {
                    foreach ($r in $batch) { $writer.WriteLine($r) }
                } finally {
                    $writer.Dispose()
                }
                $cnt = $batch.Count
                $total += $cnt
                $batch.Clear()
                Wait-Slot -DrainAll $false
                Start-VerifyWorker -ExePath $verifierPath -ArgList @("routes", $chunkPath, "$Limit", "$cnt") -ChunkPath $chunkPath -Label ("routes chunk #{0} ({1} lines)" -f $chunkIdx, $cnt)
            }
        }
    } finally {
        $reader.Dispose()
    }

    if ($batch.Count -gt 0) {
        $chunkIdx++
        $chunkPath = Join-Path $tmpDir ("routes_{0}.txt" -f $chunkIdx)
        $writer = [System.IO.StreamWriter]::new($chunkPath, $false, [System.Text.Encoding]::ASCII)
        $writer.NewLine = "`n"
        try {
            foreach ($r in $batch) { $writer.WriteLine($r) }
        } finally {
            $writer.Dispose()
        }
        $cnt = $batch.Count
        $total += $cnt
        $batch.Clear()
        Wait-Slot -DrainAll $false
        Start-VerifyWorker -ExePath $verifierPath -ArgList @("routes", $chunkPath, "$Limit", "$cnt") -ChunkPath $chunkPath -Label ("routes chunk #{0} ({1} lines)" -f $chunkIdx, $cnt)
    }

    Wait-Slot -DrainAll $true
    Write-Host ("Lean routes verified: {0} entries across {1} chunks in [0, {2}) ({3:F2}s)" -f $total, $chunkIdx, $Limit, $sw.Elapsed.TotalSeconds)
}

try {
    if (-not [string]::IsNullOrWhiteSpace($CertFile)) {
        Verify-CertsFile -Path $CertFile
    }
    if (-not [string]::IsNullOrWhiteSpace($LinksFile)) {
        Verify-LinksFile -Path $LinksFile
    }
    if (-not [string]::IsNullOrWhiteSpace($RoutesFile)) {
        Verify-RoutesFile -Path $RoutesFile
    }
} finally {
    Stop-AllActive
    if (Test-Path -LiteralPath $tmpDir) {
        Remove-Item -LiteralPath $tmpDir -Recurse -Force -ErrorAction SilentlyContinue
    }
}
