param(
    [switch]$RebuildBase,
    [switch]$SkipUpToDate,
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
$OutDir = Join-Path (Join-Path $Root "target") "lean"
$TheoryOutDir = Join-Path $OutDir "Theory"
New-Item -ItemType Directory -Force -Path $TheoryOutDir | Out-Null

$BaseModules = @("Trap", "Confluence", "Verify", "Links", "Recurrence", "Height", "Routes")
$TheoryModules = @(
    "Common",
    "Tape",
    "Church",
    "Towers",
    "Iterators",
    "SelfIter",
    "Inversion",
    "Families",
    "Closures",
    "Passive",
    "Traces",
    "Demand",
    "Separation",
    "Schemes",
    "Memory",
    "Patterns",
    "Rates",
    "Intersections",
    "Unitaries",
    "IndSchemes",
    "CounterMarks",
    "IndexedMarks",
    "Towers2",
    "SimpleTypes",
    "DecoratedChurch",
    "LambdaI",
    "NonErasing",
    "Ctl",
    "Relay"
)

$AuditTheorems = @(
    "Limb.Theory.Common.normal_I",
    "Limb.Theory.Tape.one",
    "Limb.Theory.Church.exp",
    "Limb.Theory.Church.lid2844105",
    "Limb.Theory.Church.lid2844153",
    "Limb.Theory.Church.lid3201873",
    "Limb.Theory.Church.lid3202017",
    "Limb.Theory.Church.lid8315577",
    "Limb.Theory.Towers.sound",
    "Limb.Theory.Iterators.sum",
    "Limb.Theory.Iterators.mul",
    "Limb.Theory.Iterators.pow",
    "Limb.Theory.Iterators.zero_ne_num",
    "Limb.Theory.Iterators.Arith.reduce",
    "Limb.Theory.Iterators.repeat_repeat",
    "Limb.Theory.Iterators.sum_repeated",
    "Limb.Theory.Iterators.mul_repeated",
    "Limb.Theory.Iterators.iterate",
    "Limb.Theory.Iterators.counts_B",
    "Limb.Theory.Iterators.iterate_unique",
    "Limb.Theory.Iterators.num_unique",
    "Limb.Theory.Iterators.iterate_ne_num",
    "Limb.Theory.Inversion.bodies_iff",
    "Limb.Theory.Inversion.lower_iff",
    "Limb.Theory.Inversion.survives",
    "Limb.Theory.Inversion.sources_iff",
    "Limb.Theory.Inversion.all_steps",
    "Limb.Theory.Inversion.encounter",
    "Limb.Theory.Inversion.normalGoal",
    "Limb.Theory.Inversion.minimum",
    "Limb.Theory.Inversion.minimum_five",
    "Limb.Theory.Inversion.Cursor.optimal",
    "Limb.Theory.Families.compose",
    "Limb.Theory.Families.steps",
    "Limb.Theory.Families.Entry.transfer",
    "Limb.Theory.Families.check",
    "Limb.Theory.Closures.sound",
    "Limb.Theory.Passive.lid50118297",
    "Limb.Theory.Passive.lid50149401",
    "Limb.Theory.Passive.lid51673497",
    "Limb.Theory.Passive.sizeA",
    "Limb.Theory.Passive.sizeB",
    "Limb.Theory.Passive.sizeC",
    "Limb.Theory.Traces.closed",
    "Limb.Theory.Traces.accept",
    "Limb.Theory.Demand.lid38700297",
    "Limb.Theory.Separation.cert",
    "Limb.Theory.Separation.disjoint",
    "Limb.Theory.Separation.excludes",
    "Limb.Theory.Separation.excludes_power256",
    "Limb.Theory.Schemes.composeSub",
    "Limb.Theory.Schemes.bySize",
    "Limb.Theory.Schemes.byHead",
    "Limb.Theory.Schemes.Decreases.endless",
    "Limb.Theory.Schemes.family",
    "Limb.Theory.Schemes.verified",
    "Limb.Theory.Schemes.checkLine",
    "Limb.Theory.Memory.headFamily",
    "Limb.Theory.Memory.loopHead",
    "Limb.Theory.Memory.Entry.bad",
    "Limb.Theory.Memory.check",
    "Limb.Theory.Patterns.verified",
    "Limb.Theory.Patterns.checkLine",
    "Limb.Theory.Rates.verified",
    "Limb.Theory.Rates.checkLine",
    "Limb.Theory.Intersections.verified",
    "Limb.Theory.Intersections.checkLine",
    "Limb.Theory.Unitaries.verifiedN",
    "Limb.Theory.Unitaries.verifiedU",
    "Limb.Theory.Unitaries.checkLine",
    "Limb.Theory.IndSchemes.verifyIndTerm",
    "Limb.Theory.IndSchemes.checkLine",
    "Limb.Theory.CounterMarks.gSafe",
    "Limb.Theory.CounterMarks.safe_Rel",
    "Limb.Theory.CounterMarks.verifyCounterTerm",
    "Limb.Theory.CounterMarks.checkLine",
    "Limb.Theory.SelfIter.apply_Fk",
    "Limb.Theory.SelfIter.Fk_repeated",
    "Limb.Theory.SelfIter.repeated_to_BF",
    "Limb.Theory.SelfIter.normal_lam_BF",
    "Limb.Theory.SelfIter.blcBits_lam_BF2",
    "Limb.Theory.SelfIter.n2_gt_tet2_33",
    "Limb.Theory.SelfIter.n16_gt_pent2_17",
    "Limb.Theory.SelfIter.lid623394225_certified",
    "Limb.Theory.SelfIter.lid623394177_certified",
    "Limb.Theory.IndexedMarks.noNormalFormB",
    "Limb.Theory.IndexedMarks.safeB_IRel",
    "Limb.Theory.IndexedMarks.preSafeB_IRel",
    "Limb.Theory.IndexedMarks.checkSymI_sound",
    "Limb.Theory.IndexedMarks.gSafeB2",
    "Limb.Theory.IndexedMarks.gPreSafeB2",
    "Limb.Theory.IndexedMarks.evalG2_sound",
    "Limb.Theory.IndexedMarks.verifyIndexedTerm",
    "Limb.Theory.IndexedMarks.checkLine",
    "Limb.Theory.IndexedMarks.verifyBlcIndexedLine",
    "Limb.Theory.Towers2.safeB_MD",
    "Limb.Theory.Towers2.preSafeB_MD",
    "Limb.Theory.Towers2.evalMD_sound",
    "Limb.Theory.Towers2.verifyM",
    "Limb.Theory.Towers2.fEnc_inj",
    "Limb.Theory.Towers2.safeB_F",
    "Limb.Theory.Towers2.preSafeB_F",
    "Limb.Theory.Towers2.evalF_sound",
    "Limb.Theory.Towers2.verifyF",
    "Limb.Theory.Towers2.cfEnc_inj",
    "Limb.Theory.Towers2.cfDrop_add",
    "Limb.Theory.Towers2.safeB_CF",
    "Limb.Theory.Towers2.preSafeB_CF",
    "Limb.Theory.Towers2.evalCF_sound",
    "Limb.Theory.Towers2.verifyC",
    "Limb.Theory.Towers2.verifyTowers2Term",
    "Limb.Theory.Towers2.checkLine",
    "Limb.Theory.Towers2.verifyBlcTowers2Line",
    "Limb.Theory.SimpleTypes.fundamental",
    "Limb.Theory.SimpleTypes.HasType.of_iterDev",
    "Limb.Theory.SimpleTypes.checkHomog_sound",
    "Limb.Theory.SimpleTypes.inferTy_sound",
    "Limb.Theory.SimpleTypes.verifySimpleTypeTerm_sound",
    "Limb.Theory.SimpleTypes.verifyBlcSimpleTypeLine_sound",
    "Limb.Theory.DecoratedChurch.DecNum.normal",
    "Limb.Theory.DecoratedChurch.DecNum.blcBits_le",
    "Limb.Theory.DecoratedChurch.Fpre_self_normal",
    "Limb.Theory.DecoratedChurch.delta_Fpre_normal",
    "Limb.Theory.DecoratedChurch.blcBits_lam_Upre2",
    "Limb.Theory.DecoratedChurch.delta_Jpost_normal",
    "Limb.Theory.DecoratedChurch.bb43_winner_gt_hex2_4",
    "Limb.Theory.DecoratedChurch.bb43_winner_beats_runner_up",
    "Limb.Theory.DecoratedChurch.cls_NN",
    "Limb.Theory.DecoratedChurch.cls_NA",
    "Limb.Theory.DecoratedChurch.cls_NP",
    "Limb.Theory.DecoratedChurch.cls_Const",
    "Limb.Theory.DecoratedChurch.cls_R",
    "Limb.Theory.DecoratedChurch.cls_P_ind",
    "Limb.Theory.DecoratedChurch.cls_lam_sub_P",
    "Limb.Theory.DecoratedChurch.cls_norm_lam",
    "Limb.Theory.DecoratedChurch.verifyEvenBlockTerm_sound",
    "Limb.Theory.DecoratedChurch.verifyBlcEvenBlockLine_sound",
    "Limb.Theory.LambdaI.isLambdaI_lift",
    "Limb.Theory.LambdaI.isLambdaI_subst",
    "Limb.Theory.LambdaI.uses_beta_pos",
    "Limb.Theory.LambdaI.isLambdaI_beta",
    "Limb.Theory.LambdaI.isLambdaI_steps",
    "Limb.Theory.LambdaI.Plus.subst_arg",
    "Limb.Theory.LambdaI.sn_head_expand",
    "Limb.Theory.LambdaI.lambdaI_sn",
    "Limb.Theory.LambdaI.lambdaI_subterm_div",
    "Limb.Theory.LambdaI.lambdaI_subterm_wrap_div",
    "Limb.Theory.LambdaI.SN.no_chain",
    "Limb.Theory.LambdaI.lambdaI_no_chain",
    "Limb.Theory.NonErasing.verifySubRec",
    "Limb.Theory.NonErasing.verifySubScheme",
    "Limb.Theory.NonErasing.verifyActionChain",
    "Limb.Theory.NonErasing.verifyCompGrammar",
    "Limb.Theory.NonErasing.verifyTurnStack",
    "Limb.Theory.NonErasing.verifyLambdaITerm",
    "Limb.Theory.NonErasing.checkLine",
    "Limb.Theory.NonErasing.verifyBlcLambdaILine_sound",
    "Limb.Theory.Ctl.hasNormalForm_fullNorm",
    "Limb.Theory.Ctl.fullNorm_evalSpec",
    "Limb.Theory.Ctl.checkCtlTable_sound",
    "Limb.Theory.Ctl.verifyBlcCtlLine_sound",
    "Limb.Theory.Relay.safeB_Id",
    "Limb.Theory.Relay.preSafeB_Id",
    "Limb.Theory.Relay.evalIdR_sound",
    "Limb.Theory.Relay.safeB_D",
    "Limb.Theory.Relay.preSafeB_D",
    "Limb.Theory.Relay.evalDelayR_sound",
    "Limb.Theory.Relay.verifyBlcRelayLine_sound"
)

$AllowedAxioms = @("propext", "Classical.choice", "Quot.sound")

$prevPath = $env:PATH
$prevLeanPath = $env:LEAN_PATH
Push-Location $Root
try {
    $pathSep = [System.IO.Path]::PathSeparator
    $env:PATH = "$LeanBin$pathSep$env:PATH"
    $env:LEAN_PATH = $OutDir
    $leanDir = Join-Path $Root "lean"
    $theoryLeanDir = Join-Path $leanDir "Theory"

    foreach ($base in $BaseModules) {
        $olean = Join-Path $OutDir "$base.olean"
        $src = Join-Path $leanDir "$base.lean"
        if ($RebuildBase -or -not (Test-Path $olean)) {
            if (-not (Test-Path $src)) {
                throw "Missing base dependency: neither $olean nor $src exists"
            }
            Write-Host "==> Compiling base module $base.lean" -ForegroundColor Cyan
            $out = & $lean -R lean -o $olean $src 2>&1
            if ($LASTEXITCODE -ne 0) {
                throw "Base compilation failed on $base.lean:`n$($out -join "`n")"
            }
        }
    }

    Write-Host "==> Compiling $($TheoryModules.Count) Lean 4 theory modules in lean/Theory/ (jobs=$Jobs)" -ForegroundColor Cyan
    $totalSw = [System.Diagnostics.Stopwatch]::StartNew()
    $modSet = New-Object 'System.Collections.Generic.HashSet[string]'
    foreach ($m in $TheoryModules) { [void]$modSet.Add($m) }
    $rdeps = @{}
    $indeg = @{}
    $allImports = @{}
    foreach ($m in $TheoryModules) {
        $rdeps[$m] = New-Object 'System.Collections.Generic.List[string]'
        $allImports[$m] = New-Object 'System.Collections.Generic.List[string]'
        $indeg[$m] = 0
    }
    foreach ($m in $TheoryModules) {
        $mSrc = Join-Path $theoryLeanDir "$m.lean"
        foreach ($line in [System.IO.File]::ReadAllLines($mSrc)) {
            if ($line -match '^\s*import\s+([A-Za-z0-9_.]+)') {
                $imp = $Matches[1] -replace '\.', '/'
                if (Test-Path (Join-Path $leanDir (($imp -replace '/', [System.IO.Path]::DirectorySeparatorChar) + ".lean"))) {
                    $allImports[$m].Add($imp)
                }
                if ($imp -like 'Theory/*') {
                    $sub = $imp.Substring(7)
                    if ($modSet.Contains($sub)) {
                        $rdeps[$sub].Add($m)
                        $indeg[$m]++
                    }
                }
            }
        }
    }
    $prio = @{}
    function Get-TheoryChainHeight([string]$m) {
        if ($prio.ContainsKey($m)) { return $prio[$m] }
        $best = 0
        foreach ($nxt in $rdeps[$m]) {
            $h = 1 + (Get-TheoryChainHeight $nxt)
            if ($h -gt $best) { $best = $h }
        }
        $prio[$m] = $best
        return $best
    }
    foreach ($m in $TheoryModules) { [void](Get-TheoryChainHeight $m) }

    $ready = New-Object 'System.Collections.Generic.List[string]'
    foreach ($m in $TheoryModules) {
        if ($indeg[$m] -eq 0) { $ready.Add($m) }
    }
    $running = New-Object 'System.Collections.Generic.List[object]'
    $completed = 0
    $skipped = 0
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
                $src = Join-Path $theoryLeanDir "$mod.lean"
                $olean = Join-Path $TheoryOutDir "$mod.olean"
                $upToDate = $false
                if ($SkipUpToDate -and (Test-Path $olean)) {
                    $oTime = (Get-Item $olean).LastWriteTimeUtc
                    $upToDate = ($oTime -ge (Get-Item $src).LastWriteTimeUtc)
                    if ($upToDate) {
                        foreach ($imp in $allImports[$mod]) {
                            $dRel = $imp -replace '/', [System.IO.Path]::DirectorySeparatorChar
                            $dOlean = Join-Path $OutDir "$dRel.olean"
                            if (-not (Test-Path $dOlean) -or $oTime -lt (Get-Item $dOlean).LastWriteTimeUtc) {
                                $upToDate = $false
                                break
                            }
                        }
                    }
                }
                if ($upToDate) {
                    $skipped++
                    $completed++
                    foreach ($nxt in $rdeps[$mod]) {
                        $indeg[$nxt]--
                        if ($indeg[$nxt] -eq 0) { $ready.Add($nxt) }
                    }
                    continue
                }
                $psi = New-Object System.Diagnostics.ProcessStartInfo
                $psi.FileName = $lean
                $psi.Arguments = "-R lean -o `"$olean`" `"$src`""
                $psi.WorkingDirectory = $Root
                $psi.UseShellExecute = $false
                $psi.RedirectStandardOutput = $true
                $psi.RedirectStandardError = $true
                $psi.EnvironmentVariables["LEAN_PATH"] = $OutDir
                $sw = [System.Diagnostics.Stopwatch]::StartNew()
                $proc = [System.Diagnostics.Process]::Start($psi)
                $running.Add([PSCustomObject]@{
                    Mod = $mod
                    Proc = $proc
                    OutTask = $proc.StandardOutput.ReadToEndAsync()
                    ErrTask = $proc.StandardError.ReadToEndAsync()
                    Sw = $sw
                })
            }
            if ($running.Count -gt 0) {
                $anyDone = $false
                for ($r = $running.Count - 1; $r -ge 0; $r--) {
                    $job = $running[$r]
                    if ($job.Proc.HasExited) {
                        $anyDone = $true
                        $job.Proc.WaitForExit()
                        $job.Sw.Stop()
                        $stdout = $job.OutTask.GetAwaiter().GetResult()
                        $stderr = $job.ErrTask.GetAwaiter().GetResult()
                        $code = $job.Proc.ExitCode
                        $job.Proc.Dispose()
                        $running.RemoveAt($r)
                        $combined = @($stdout, $stderr) -join "`n"
                        if ($code -ne 0) {
                            throw "Lean compilation failed on lean/Theory/$($job.Mod).lean:`n$($combined.Trim())"
                        }
                        if ($combined.Trim().Length -gt 0) {
                            throw "Unexpected warnings/output on lean/Theory/$($job.Mod).lean:`n$($combined.Trim())"
                        }
                        Write-Host ("  [ok] Theory.{0,-15} ({1,4} ms)" -f $job.Mod, $job.Sw.ElapsedMilliseconds)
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
        if ($completed -ne $TheoryModules.Count) {
            throw "Lean Theory DAG cycle or unresolved dependency: compiled $completed/$($TheoryModules.Count) modules"
        }
        if ($skipped -gt 0) {
            Write-Host "  [ok] Reused $skipped up-to-date Theory/*.olean modules"
        }
    } finally {
        foreach ($job in $running) {
            try { if (-not $job.Proc.HasExited) { $job.Proc.Kill() } } catch {}
            try { $job.Proc.Dispose() } catch {}
        }
    }
    $totalSw.Stop()

    Write-Host "==> Running kernel axiom audit on $($AuditTheorems.Count) theorems" -ForegroundColor Cyan
    $lines = New-Object System.Collections.Generic.List[string]
    foreach ($mod in $TheoryModules) {
        $lines.Add("import Theory.$mod")
    }
    foreach ($thm in $AuditTheorems) {
        $lines.Add("#print axioms $thm")
    }
    $auditInput = ($lines -join "`n") + "`n"
    $auditOut = $auditInput | & $lean --stdin -R lean 2>&1
    if ($LASTEXITCODE -ne 0) {
        throw "Axiom audit failed:`n$($auditOut -join "`n")"
    }

    $checkedCount = 0
    foreach ($line in $auditOut) {
        $text = $line.ToString()
        if ($text -match "sorryAx|ofReduceBool|trustCompiler") {
            throw "Disallowed axiom detected: $text"
        }
        if ($text -match "^'([^']+)' does not depend on any axioms$") {
            $checkedCount++
        } elseif ($text -match "^'([^']+)' depends on axioms: \[([^\]]+)\]$") {
            $checkedCount++
            $axioms = $Matches[2] -split ",\s*"
            foreach ($ax in $axioms) {
                if ($AllowedAxioms -notcontains $ax) {
                    throw "Non-standard axiom '$ax' in: $text"
                }
            }
        } elseif ($text.Trim().Length -gt 0) {
            throw "Unexpected axiom audit output: $text"
        }
    }
    if ($checkedCount -ne $AuditTheorems.Count) {
        throw "Expected $($AuditTheorems.Count) audited theorems, saw $checkedCount"
    }

    Write-Host ("LEAN THEORY VERIFICATION PASSED: {0}/{0} modules ({1} ms), {2} theorems audited, 0 warnings, standard axioms only." -f $TheoryModules.Count, $totalSw.ElapsedMilliseconds, $checkedCount) -ForegroundColor Green
} finally {
    Pop-Location
    $env:PATH = $prevPath
    $env:LEAN_PATH = $prevLeanPath
}
