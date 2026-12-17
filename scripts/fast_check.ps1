param(
    [switch]$Release
)
$ErrorActionPreference = "Stop"

$Root = Split-Path -Parent $PSScriptRoot
Push-Location $Root
try {
    Write-Host "==> 1. Python reference oracle & differential tests" -ForegroundColor Cyan
    $env:PYTHONPATH = "$Root\python"
    python "$Root\python\limb\oracle.py"
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    if (Test-Path "$Root\tests\test_differential.py") {
        python -m unittest discover -s "$Root\tests" -v
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }

    Write-Host "==> 2. cargo fmt --check" -ForegroundColor Cyan
    cargo fmt --all -- --check
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    if (Test-Path "$Root\crates\limb-py\Cargo.toml") {
        cargo fmt --manifest-path "$Root\crates\limb-py\Cargo.toml" -- --check
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }
    $hasBlind = (Test-Path "$Root\crates\limb-blind\Cargo.toml") -and (Test-Path "$Root\..\Blind\crates\blind-core\Cargo.toml")
    if ($hasBlind) {
        cargo fmt --manifest-path "$Root\crates\limb-blind\Cargo.toml" -- --check
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }

    Write-Host "==> 3. cargo clippy --workspace --all-targets -- -D warnings" -ForegroundColor Cyan
    cargo clippy --workspace --all-targets -- -D warnings
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    if (Test-Path "$Root\crates\limb-py\Cargo.toml") {
        cargo clippy --manifest-path "$Root\crates\limb-py\Cargo.toml" --all-targets -- -D warnings
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }
    if ($hasBlind) {
        cargo clippy --manifest-path "$Root\crates\limb-blind\Cargo.toml" --all-targets -- -D warnings
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }

    Write-Host "==> 4. wasm32-unknown-unknown portability check (6 pure core crates)" -ForegroundColor Cyan
    cargo check -p limb-codec -p limb-arith -p limb-eval -p limb-prove -p limb-index -p limb-ait --lib --target wasm32-unknown-unknown
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    if ($hasBlind) {
        cargo check --manifest-path "$Root\crates\limb-blind\Cargo.toml" --lib --target wasm32-unknown-unknown
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }

    $testArgs = if ($Release) { @("--release") } else { @("--profile", "fast-test") }
    $profileLabel = if ($Release) { "release" } else { "fast-test" }
    Write-Host "==> 5. cargo test ($profileLabel) --workspace" -ForegroundColor Cyan
    cargo test @testArgs --workspace
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    if ($hasBlind) {
        cargo test @testArgs --manifest-path "$Root\crates\limb-blind\Cargo.toml"
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }

    Write-Host "==> 6. File size cap check (< 1000 physical LOC)" -ForegroundColor Cyan
    $oversized = Get-ChildItem -Path "$Root\crates", "$Root\python", "$Root\tests", "$Root\lean", "$Root\scripts" -Recurse -Include *.rs, *.py, *.lean, *.ps1 |
        Where-Object { $_.FullName -notmatch '\\(target|\.lake|__pycache__)\\' } |
        ForEach-Object {
            $lines = [System.IO.File]::ReadAllLines($_.FullName).Length
            if ($lines -ge 1000) { "$($_.FullName): $lines lines" }
        }
    if ($oversized) {
        Write-Error "Files exceeding 1000 LOC cap:`n$($oversized -join "`n")"
        exit 1
    }

    Write-Host "ALL CHECKS PASSED." -ForegroundColor Green
} finally {
    Pop-Location
}
