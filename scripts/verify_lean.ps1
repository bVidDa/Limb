param(
    [string]$CertFile = "",
    [int]$Limit = 1000000,
    [int]$Expected = 0,
    [string]$LinksFile = "",
    [int]$LinksExpected = 0,
    [string]$RoutesFile = "",
    [int]$RoutesExpected = 0,
    [string]$SchemesFile = "",
    [int]$SchemesExpected = 0,
    [string]$MemoryFile = "",
    [string]$PatternsFile = "",
    [int]$PatternsExpected = 0,
    [string]$RatesFile = "",
    [int]$RatesExpected = 0,
    [string]$IntersectionsFile = "",
    [int]$IntersectionsExpected = 0,
    [string]$UnitariesFile = "",
    [int]$UnitariesExpected = 0,
    [string]$IndSchemesFile = "",
    [int]$IndSchemesExpected = 0,
    [string]$CounterMarksFile = "",
    [int]$CounterMarksExpected = 0,
    [string]$IndexedMarksFile = "",
    [int]$IndexedMarksExpected = 0,
    [string]$Towers2File = "",
    [int]$Towers2Expected = 0,
    [string]$LambdaIFile = "",
    [int]$LambdaIExpected = 0,
    [string]$CtlFile = "",
    [int]$CtlExpected = 0,
    [string]$RelayFile = "",
    [int]$RelayExpected = 0,
    [string]$BlcFile = "",
    [int]$BlcExpected = 0,
    [switch]$Theory,
    [switch]$Force,
    [int]$Jobs = 0
)

$ErrorActionPreference = "Stop"
if ($Jobs -le 0) {
    $Jobs = [Math]::Max(1, [Math]::Min([Environment]::ProcessorCount, 8))
}
$Root = Split-Path -Parent $PSScriptRoot
$IsWin = ($env:OS -eq "Windows_NT") -or ($PSVersionTable.Platform -eq "Win32NT")
$LeanBin = Join-Path (& lean --print-prefix).Trim() "bin"
$lean = Join-Path $LeanBin $(if ($IsWin) { "lean.exe" } else { "lean" })
$leanc = Join-Path $LeanBin $(if ($IsWin) { "leanc.exe" } else { "leanc" })
$OutDir = Join-Path (Join-Path $Root "target") "lean"
$VerifierExe = Join-Path $OutDir $(if ($IsWin) { "limb_verify.exe" } else { "limb_verify" })
New-Item -ItemType Directory -Force -Path (Join-Path $OutDir "Theory") | Out-Null

$Modules = @(
    "Trap",
    "Confluence",
    "OmegaCore",
    "Verify",
    "Omega",
    "Links",
    "Recurrence",
    "Height",
    "Routes",
    "Theory/Common",
    "Theory/Church",
    "Theory/Closures",
    "Theory/Schemes",
    "Theory/Memory",
    "Theory/Patterns",
    "Theory/Rates",
    "Theory/Intersections",
    "Theory/Unitaries",
    "Theory/IndSchemes",
    "Theory/CounterMarks",
    "Theory/IndexedMarks",
    "Theory/Towers2",
    "Theory/SimpleTypes",
    "Theory/DecoratedChurch",
    "Theory/LambdaI",
    "Theory/NonErasing",
    "Theory/Ctl",
    "Theory/Relay",
    "Theory/IsolatedPump",
    "Theory/TauMarks",
    "Theory/HoleReturn",
    "Theory/WordMachinesCore",
    "Theory/WordMachinesTL",
    "Theory/WordMachinesRS",
    "Theory/WordMachinesUP",
    "Theory/WordMachinesDCBase",
    "Theory/WordMachinesDCProbe",
    "Theory/WordMachinesDC",
    "Theory/WordMachines",
    "Theory/ExponentStack",
    "Theory/EndoClassesCore",
    "Theory/EndoClasses",
    "Theory/BohmLoopWeak",
    "Theory/BohmLoopMulti",
    "Theory/BohmLoop",
    "Theory/DemandNormCore",
    "Theory/DemandNorm",
    "Theory/PreTrap",
    "Theory/CounterLoopCore",
    "Theory/CounterLoop",
    "Theory/SystemF",
    "Theory/Families",
    "Theory/BetaLength",
    "Theory/NormalOrder",
    "Theory/EtaPostpone",
    "Theory/KrivineParam",
    "Theory/CounterLoopIndPeel",
    "Theory/DagNorm",
    "Theory/KrivineParamStepsCore",
    "Theory/KrivineParamSteps",
    "Theory/AppRepPeel",
    "Theory/KrivinePds",
    "Theory/KConveyor",
    "Theory/NonErasingPeel",
    "Theory/KAlgebraNorm",
    "BlcVerifyExt",
    "BlcVerify",
    "BlcParallel",
    "Audit"
)

$prevPath = $env:PATH
$prevLeanPath = $env:LEAN_PATH
Push-Location $Root
try {
    $pathSep = [System.IO.Path]::PathSeparator
    $env:PATH = "$LeanBin$pathSep$env:PATH"
    $env:LEAN_PATH = $OutDir
    $leanDir = Join-Path $Root "lean"

    Write-Host "==> Compiling Lean 4 trust kernel ($($Modules.Count) modules, jobs=$Jobs)" -ForegroundColor Cyan
    $modSet = New-Object 'System.Collections.Generic.HashSet[string]'
    foreach ($m in $Modules) { [void]$modSet.Add($m) }
    $rdeps = @{}
    $indeg = @{}
    $localDeps = @{}
    foreach ($m in $Modules) {
        $rdeps[$m] = New-Object 'System.Collections.Generic.List[string]'
        $localDeps[$m] = New-Object 'System.Collections.Generic.List[string]'
        $indeg[$m] = 0
    }
    foreach ($m in $Modules) {
        $mRel = $m -replace '/', [System.IO.Path]::DirectorySeparatorChar
        $mSrc = Join-Path $leanDir "$mRel.lean"
        foreach ($line in [System.IO.File]::ReadAllLines($mSrc)) {
            if ($line -match '^\s*import\s+([A-Za-z0-9_.]+)') {
                $imp = $Matches[1] -replace '\.', '/'
                if ($modSet.Contains($imp)) {
                    $rdeps[$imp].Add($m)
                    $localDeps[$m].Add($imp)
                    $indeg[$m]++
                }
            }
        }
    }
    $prio = @{}
    function Get-ChainHeight([string]$m) {
        if ($prio.ContainsKey($m)) { return $prio[$m] }
        $best = 0
        foreach ($nxt in $rdeps[$m]) {
            $h = 1 + (Get-ChainHeight $nxt)
            if ($h -gt $best) { $best = $h }
        }
        $prio[$m] = $best
        return $best
    }
    foreach ($m in $Modules) { [void](Get-ChainHeight $m) }

    $ready = New-Object 'System.Collections.Generic.List[string]'
    foreach ($m in $Modules) {
        if ($indeg[$m] -eq 0) { $ready.Add($m) }
    }
    $running = New-Object 'System.Collections.Generic.List[object]'
    $compiledAny = $false
    $completed = 0
    try {
        while ($ready.Count -gt 0 -or $running.Count -gt 0) {
            while ($ready.Count -gt 0 -and $running.Count -lt $Jobs) {
                $bestIdx = 0
                $bestH = $prio[$ready[0]]
                for ($k = 1; $k -lt $ready.Count; $k++) {
                    $kh = $prio[$ready[$k]]
                    if ($kh -gt $bestH) { $bestH = $kh; $bestIdx = $k }
                }
                $mod = $ready[$bestIdx]
                $ready.RemoveAt($bestIdx)
                $modRel = $mod -replace '/', [System.IO.Path]::DirectorySeparatorChar
                $src = Join-Path $leanDir "$modRel.lean"
                $olean = Join-Path $OutDir "$modRel.olean"
                $cOut = Join-Path $OutDir "$modRel.c"
                $upToDate = $false
                if (-not $Force -and (Test-Path $olean) -and (Test-Path $cOut)) {
                    $oTime = (Get-Item $olean).LastWriteTimeUtc
                    $cTime = (Get-Item $cOut).LastWriteTimeUtc
                    $outTime = if ($oTime -lt $cTime) { $oTime } else { $cTime }
                    $upToDate = ($outTime -ge (Get-Item $src).LastWriteTimeUtc)
                    if ($upToDate) {
                        foreach ($dep in $localDeps[$mod]) {
                            $dRel = $dep -replace '/', [System.IO.Path]::DirectorySeparatorChar
                            $dOlean = Join-Path $OutDir "$dRel.olean"
                            if (-not (Test-Path $dOlean) -or $outTime -lt (Get-Item $dOlean).LastWriteTimeUtc) {
                                $upToDate = $false
                                break
                            }
                        }
                    }
                }
                if ($upToDate) {
                    $completed++
                    foreach ($nxt in $rdeps[$mod]) {
                        $indeg[$nxt]--
                        if ($indeg[$nxt] -eq 0) { $ready.Add($nxt) }
                    }
                    continue
                }
                $compiledAny = $true
                $psi = New-Object System.Diagnostics.ProcessStartInfo
                $psi.FileName = $lean
                $psi.Arguments = "-R lean -o `"$olean`" -c `"$cOut`" `"$src`""
                $psi.WorkingDirectory = $Root
                $psi.UseShellExecute = $false
                $psi.RedirectStandardOutput = $true
                $psi.RedirectStandardError = $true
                $psi.EnvironmentVariables["LEAN_PATH"] = $OutDir
                $proc = [System.Diagnostics.Process]::Start($psi)
                $running.Add([PSCustomObject]@{
                    Mod = $mod
                    Proc = $proc
                    OutTask = $proc.StandardOutput.ReadToEndAsync()
                    ErrTask = $proc.StandardError.ReadToEndAsync()
                })
            }
            if ($running.Count -gt 0) {
                $anyDone = $false
                for ($r = $running.Count - 1; $r -ge 0; $r--) {
                    $job = $running[$r]
                    if ($job.Proc.HasExited) {
                        $anyDone = $true
                        $job.Proc.WaitForExit()
                        $stdout = $job.OutTask.GetAwaiter().GetResult()
                        $stderr = $job.ErrTask.GetAwaiter().GetResult()
                        $code = $job.Proc.ExitCode
                        $job.Proc.Dispose()
                        $running.RemoveAt($r)
                        if ($code -ne 0) {
                            $combined = (@($stdout, $stderr) -join "`n").Trim()
                            throw "Lean compilation failed on $($job.Mod).lean:`n$combined"
                        }
                        $completed++
                        foreach ($nxt in $rdeps[$job.Mod]) {
                            $indeg[$nxt]--
                            if ($indeg[$nxt] -eq 0) { $ready.Add($nxt) }
                        }
                    }
                }
                if (-not $anyDone) { [System.Threading.Thread]::Sleep(20) }
            }
        }
        if ($completed -ne $Modules.Count) {
            throw "Lean DAG cycle or unresolved dependency: compiled $completed/$($Modules.Count) modules"
        }
    } finally {
        foreach ($job in $running) {
            try { if (-not $job.Proc.HasExited) { $job.Proc.Kill() } } catch {}
            try { $job.Proc.Dispose() } catch {}
        }
    }
    $cFiles = @($Modules | ForEach-Object {
        $modRel = $_ -replace '/', [System.IO.Path]::DirectorySeparatorChar
        Join-Path $OutDir "$modRel.c"
    })

    $needLink = $Force -or $compiledAny -or (-not (Test-Path $VerifierExe))
    if (-not $needLink) {
        $exeTime = (Get-Item $VerifierExe).LastWriteTimeUtc
        foreach ($cf in $cFiles) {
            if ((Get-Item $cf).LastWriteTimeUtc -gt $exeTime) { $needLink = $true; break }
        }
    }
    if ($needLink) {
        Write-Host "==> Linking native Lean 4 verifier ($VerifierExe)" -ForegroundColor Cyan
        & $leanc -O2 -o $VerifierExe @cFiles
        if ($LASTEXITCODE -ne 0) { throw "leanc linking failed" }
    } else {
        Write-Host "==> Native Lean 4 verifier up-to-date ($VerifierExe)" -ForegroundColor Cyan
    }

    if ($CertFile) {
        Write-Host "==> Verifying certificate file: $CertFile" -ForegroundColor Cyan
        & $VerifierExe certs $CertFile $Limit $Expected
        if ($LASTEXITCODE -ne 0) { throw "Lean certificate verification failed" }
    }
    if ($LinksFile) {
        Write-Host "==> Verifying links file: $LinksFile" -ForegroundColor Cyan
        & $VerifierExe links $LinksFile $LinksExpected $Limit
        if ($LASTEXITCODE -ne 0) { throw "Lean links verification failed" }
    }
    if ($RoutesFile) {
        Write-Host "==> Verifying routes file: $RoutesFile" -ForegroundColor Cyan
        if ($RoutesExpected -gt 0) {
            & $VerifierExe routes $RoutesFile $Limit $RoutesExpected
        } else {
            & $VerifierExe routes $RoutesFile $Limit
        }
        if ($LASTEXITCODE -ne 0) { throw "Lean routes verification failed" }
    }
    if ($SchemesFile) {
        Write-Host "==> Verifying schemes file: $SchemesFile" -ForegroundColor Cyan
        & $VerifierExe schemes $SchemesFile $SchemesExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean schemes verification failed" }
    }
    if ($MemoryFile) {
        Write-Host "==> Verifying memory file: $MemoryFile" -ForegroundColor Cyan
        & $VerifierExe memory $MemoryFile
        if ($LASTEXITCODE -ne 0) { throw "Lean memory verification failed" }
    }
    if ($PatternsFile) {
        Write-Host "==> Verifying patterns file: $PatternsFile" -ForegroundColor Cyan
        & $VerifierExe patterns $PatternsFile $PatternsExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean patterns verification failed" }
    }
    if ($RatesFile) {
        Write-Host "==> Verifying rates file: $RatesFile" -ForegroundColor Cyan
        & $VerifierExe rates $RatesFile $RatesExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean rates verification failed" }
    }
    if ($IntersectionsFile) {
        Write-Host "==> Verifying intersections file: $IntersectionsFile" -ForegroundColor Cyan
        & $VerifierExe intersections $IntersectionsFile $IntersectionsExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean intersections verification failed" }
    }
    if ($UnitariesFile) {
        Write-Host "==> Verifying unitaries file: $UnitariesFile" -ForegroundColor Cyan
        & $VerifierExe unitaries $UnitariesFile $UnitariesExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean unitaries verification failed" }
    }
    if ($IndSchemesFile) {
        Write-Host "==> Verifying inductive schemes file: $IndSchemesFile" -ForegroundColor Cyan
        & $VerifierExe indschemes $IndSchemesFile $IndSchemesExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean inductive schemes verification failed" }
    }
    if ($CounterMarksFile) {
        Write-Host "==> Verifying counter-marks file: $CounterMarksFile" -ForegroundColor Cyan
        & $VerifierExe countermarks $CounterMarksFile $CounterMarksExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean counter-marks verification failed" }
    }
    if ($IndexedMarksFile) {
        Write-Host "==> Verifying indexed-marks file: $IndexedMarksFile" -ForegroundColor Cyan
        & $VerifierExe indexedmarks $IndexedMarksFile $IndexedMarksExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean indexed-marks verification failed" }
    }
    if ($Towers2File) {
        Write-Host "==> Verifying Towers2 file: $Towers2File" -ForegroundColor Cyan
        & $VerifierExe towers2 $Towers2File $Towers2Expected
        if ($LASTEXITCODE -ne 0) { throw "Lean Towers2 verification failed" }
    }
    if ($LambdaIFile) {
        Write-Host "==> Verifying LambdaI file: $LambdaIFile" -ForegroundColor Cyan
        & $VerifierExe lambdai $LambdaIFile $LambdaIExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean LambdaI verification failed" }
    }
    if ($CtlFile) {
        Write-Host "==> Verifying CTL file: $CtlFile" -ForegroundColor Cyan
        & $VerifierExe ctl $CtlFile $CtlExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean CTL verification failed" }
    }
    if ($RelayFile) {
        Write-Host "==> Verifying Relay file: $RelayFile" -ForegroundColor Cyan
        & $VerifierExe relay $RelayFile $RelayExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean Relay verification failed" }
    }
    if ($BlcFile) {
        Write-Host "==> Verifying BLC divergence file: $BlcFile" -ForegroundColor Cyan
        if ($BlcExpected -gt 0) {
            & $VerifierExe blc $BlcFile $BlcExpected
        } else {
            & $VerifierExe blc $BlcFile
        }
        if ($LASTEXITCODE -ne 0) { throw "Lean BLC verification failed" }
    }
    if ($Theory) {
        Write-Host "==> Verifying Lean 4 engine-theory suite (lean/Theory/*)" -ForegroundColor Cyan
        $psExe = if ($IsWin) { "powershell" } else { "pwsh" }
        $theoryArgs = @("-NoProfile", "-ExecutionPolicy", "Bypass", "-File", (Join-Path $PSScriptRoot "verify_lean_theory.ps1"), "-Jobs", "$Jobs")
        if (-not $Force) { $theoryArgs += "-SkipUpToDate" }
        & $psExe @theoryArgs
        if ($LASTEXITCODE -ne 0) { throw "Lean theory suite verification failed" }
    }
    Write-Host "LEAN VERIFICATION PASSED." -ForegroundColor Green
} finally {
    Pop-Location
    $env:PATH = $prevPath
    $env:LEAN_PATH = $prevLeanPath
}
