param(
    [string]$CertFile = "",
    [int]$Limit = 1000000,
    [int]$Expected = 0
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $PSScriptRoot
$LeanBin = Join-Path (& lean --print-prefix) "bin"
$lean = Join-Path $LeanBin "lean.exe"
$leanc = Join-Path $LeanBin "leanc.exe"
$OutDir = Join-Path $Root "target\lean"
New-Item -ItemType Directory -Force -Path $OutDir | Out-Null

$prevPath = $env:PATH
$prevLeanPath = $env:LEAN_PATH
Push-Location $Root
try {
    $env:PATH = "$LeanBin;$env:PATH"
    $env:LEAN_PATH = $OutDir

    Write-Host "==> Compiling Lean 4 trust kernel (Trap, Confluence, Verify, Audit)" -ForegroundColor Cyan
    foreach ($mod in @("Trap", "Confluence", "Verify", "Audit")) {
        & $lean -R lean -o "$OutDir\$mod.olean" -c "$OutDir\$mod.c" "lean\$mod.lean"
        if ($LASTEXITCODE -ne 0) { throw "Lean compilation failed on $mod.lean" }
    }

    Write-Host "==> Linking native Lean 4 verifier (target\lean\limb_verify.exe)" -ForegroundColor Cyan
    & $leanc -O2 -o "$OutDir\limb_verify.exe" `
        "$OutDir\Trap.c" "$OutDir\Confluence.c" "$OutDir\Verify.c" "$OutDir\Audit.c"
    if ($LASTEXITCODE -ne 0) { throw "leanc linking failed" }

    if ($CertFile) {
        Write-Host "==> Verifying certificate file: $CertFile" -ForegroundColor Cyan
        & "$OutDir\limb_verify.exe" $CertFile $Limit $Expected
        if ($LASTEXITCODE -ne 0) { throw "Lean certificate verification failed" }
    }
    Write-Host "LEAN VERIFICATION PASSED." -ForegroundColor Green
} finally {
    Pop-Location
    $env:PATH = $prevPath
    $env:LEAN_PATH = $prevLeanPath
}
