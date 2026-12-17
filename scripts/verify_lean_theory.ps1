param(
    [switch]$RebuildBase
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $PSScriptRoot
$IsWin = ($env:OS -eq "Windows_NT") -or ($PSVersionTable.Platform -eq "Win32NT")
$LeanBin = Join-Path (& lean --print-prefix).Trim() "bin"
$lean = Join-Path $LeanBin $(if ($IsWin) { "lean.exe" } else { "lean" })
$OutDir = Join-Path (Join-Path $Root "target") "lean"
$TheoryOutDir = Join-Path $OutDir "Theory"
New-Item -ItemType Directory -Force -Path $TheoryOutDir | Out-Null

$BaseModules = @("Trap", "Confluence", "Verify", "Recurrence", "Height")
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
    "Towers2"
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
    "Limb.Theory.Towers2.verifyBlcTowers2Line"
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

    Write-Host "==> Compiling $($TheoryModules.Count) Lean 4 theory modules in lean/Theory/" -ForegroundColor Cyan
    $totalSw = [System.Diagnostics.Stopwatch]::StartNew()
    foreach ($mod in $TheoryModules) {
        $src = Join-Path $theoryLeanDir "$mod.lean"
        $olean = Join-Path $TheoryOutDir "$mod.olean"
        $sw = [System.Diagnostics.Stopwatch]::StartNew()
        $out = & $lean -R lean -o $olean $src 2>&1
        $code = $LASTEXITCODE
        $sw.Stop()
        if ($code -ne 0) {
            throw "Lean compilation failed on lean/Theory/$mod.lean:`n$($out -join "`n")"
        }
        $nonEmpty = @($out | Where-Object { $_.ToString().Trim().Length -gt 0 })
        if ($nonEmpty.Count -gt 0) {
            throw "Unexpected warnings/output on lean/Theory/$mod.lean:`n$($nonEmpty -join "`n")"
        }
        Write-Host ("  [ok] Theory.{0,-12} ({1,4} ms)" -f $mod, $sw.ElapsedMilliseconds)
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
