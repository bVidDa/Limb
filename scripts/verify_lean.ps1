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
    [string]$BlcFile = "",
    [int]$BlcExpected = 0,
    [switch]$Theory
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $PSScriptRoot
$LeanBin = Join-Path (& lean --print-prefix) "bin"
$lean = Join-Path $LeanBin "lean.exe"
$leanc = Join-Path $LeanBin "leanc.exe"
$OutDir = Join-Path $Root "target\lean"
New-Item -ItemType Directory -Force -Path (Join-Path $OutDir "Theory") | Out-Null

$Modules = @(
    "Trap",
    "Confluence",
    "Verify",
    "Omega",
    "Links",
    "Recurrence",
    "Height",
    "Routes",
    "Theory\Common",
    "Theory\Schemes",
    "Theory\Memory",
    "Theory\Patterns",
    "Theory\Rates",
    "Theory\Intersections",
    "Theory\Unitaries",
    "Theory\IndSchemes",
    "Theory\CounterMarks",
    "Theory\IndexedMarks",
    "Theory\Towers2",
    "BlcVerify",
    "Audit"
)

$prevPath = $env:PATH
$prevLeanPath = $env:LEAN_PATH
Push-Location $Root
try {
    $env:PATH = "$LeanBin;$env:PATH"
    $env:LEAN_PATH = $OutDir

    Write-Host "==> Compiling Lean 4 trust kernel ($($Modules -join ', '))" -ForegroundColor Cyan
    $cFiles = @()
    foreach ($mod in $Modules) {
        & $lean -R lean -o "$OutDir\$mod.olean" -c "$OutDir\$mod.c" "lean\$mod.lean"
        if ($LASTEXITCODE -ne 0) { throw "Lean compilation failed on $mod.lean" }
        $cFiles += "$OutDir\$mod.c"
    }

    Write-Host "==> Linking native Lean 4 verifier (target\lean\limb_verify.exe)" -ForegroundColor Cyan
    & $leanc -O2 -o "$OutDir\limb_verify.exe" @cFiles
    if ($LASTEXITCODE -ne 0) { throw "leanc linking failed" }

    if ($CertFile) {
        Write-Host "==> Verifying certificate file: $CertFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" certs $CertFile $Limit $Expected
        if ($LASTEXITCODE -ne 0) { throw "Lean certificate verification failed" }
    }
    if ($LinksFile) {
        Write-Host "==> Verifying links file: $LinksFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" links $LinksFile $LinksExpected $Limit
        if ($LASTEXITCODE -ne 0) { throw "Lean links verification failed" }
    }
    if ($RoutesFile) {
        Write-Host "==> Verifying routes file: $RoutesFile" -ForegroundColor Cyan
        if ($RoutesExpected -gt 0) {
            & "$OutDir\limb_verify.exe" routes $RoutesFile $Limit $RoutesExpected
        } else {
            & "$OutDir\limb_verify.exe" routes $RoutesFile $Limit
        }
        if ($LASTEXITCODE -ne 0) { throw "Lean routes verification failed" }
    }
    if ($SchemesFile) {
        Write-Host "==> Verifying schemes file: $SchemesFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" schemes $SchemesFile $SchemesExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean schemes verification failed" }
    }
    if ($MemoryFile) {
        Write-Host "==> Verifying memory file: $MemoryFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" memory $MemoryFile
        if ($LASTEXITCODE -ne 0) { throw "Lean memory verification failed" }
    }
    if ($PatternsFile) {
        Write-Host "==> Verifying patterns file: $PatternsFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" patterns $PatternsFile $PatternsExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean patterns verification failed" }
    }
    if ($RatesFile) {
        Write-Host "==> Verifying rates file: $RatesFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" rates $RatesFile $RatesExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean rates verification failed" }
    }
    if ($IntersectionsFile) {
        Write-Host "==> Verifying intersections file: $IntersectionsFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" intersections $IntersectionsFile $IntersectionsExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean intersections verification failed" }
    }
    if ($UnitariesFile) {
        Write-Host "==> Verifying unitaries file: $UnitariesFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" unitaries $UnitariesFile $UnitariesExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean unitaries verification failed" }
    }
    if ($IndSchemesFile) {
        Write-Host "==> Verifying inductive schemes file: $IndSchemesFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" indschemes $IndSchemesFile $IndSchemesExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean inductive schemes verification failed" }
    }
    if ($CounterMarksFile) {
        Write-Host "==> Verifying counter-marks file: $CounterMarksFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" countermarks $CounterMarksFile $CounterMarksExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean counter-marks verification failed" }
    }
    if ($IndexedMarksFile) {
        Write-Host "==> Verifying indexed-marks file: $IndexedMarksFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" indexedmarks $IndexedMarksFile $IndexedMarksExpected
        if ($LASTEXITCODE -ne 0) { throw "Lean indexed-marks verification failed" }
    }
    if ($Towers2File) {
        Write-Host "==> Verifying Towers2 file: $Towers2File" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" towers2 $Towers2File $Towers2Expected
        if ($LASTEXITCODE -ne 0) { throw "Lean Towers2 verification failed" }
    }
    if ($BlcFile) {
        Write-Host "==> Verifying BLC divergence file: $BlcFile" -ForegroundColor Cyan
        if ($BlcExpected -gt 0) {
            & "$OutDir\limb_verify.exe" blc $BlcFile $BlcExpected
        } else {
            & "$OutDir\limb_verify.exe" blc $BlcFile
        }
        if ($LASTEXITCODE -ne 0) { throw "Lean BLC verification failed" }
    }
    if ($Theory) {
        Write-Host "==> Verifying Lean 4 engine-theory suite (lean\Theory\*)" -ForegroundColor Cyan
        & powershell -NoProfile -ExecutionPolicy Bypass -File (Join-Path $PSScriptRoot "verify_lean_theory.ps1")
        if ($LASTEXITCODE -ne 0) { throw "Lean theory suite verification failed" }
    }
    Write-Host "LEAN VERIFICATION PASSED." -ForegroundColor Green
} finally {
    Pop-Location
    $env:PATH = $prevPath
    $env:LEAN_PATH = $prevLeanPath
}
