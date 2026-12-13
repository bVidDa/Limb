$ErrorActionPreference = "Stop"

$Root = Split-Path -Parent $PSScriptRoot
Push-Location $Root
try {
    Write-Host "==> 1. Python reference oracle self-test" -ForegroundColor Cyan
    $env:PYTHONPATH = "$Root\python"
    python "$Root\python\limb\oracle.py"
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

    $members = Select-String -Path "$Root\Cargo.toml" -Pattern 'crates/' -Quiet
    if ($members) {
        Write-Host "==> 2. cargo fmt --check" -ForegroundColor Cyan
        cargo fmt --all -- --check
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

        Write-Host "==> 3. cargo clippy --workspace --all-targets -- -D warnings" -ForegroundColor Cyan
        cargo clippy --workspace --all-targets -- -D warnings
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

        Write-Host "==> 4. wasm32-unknown-unknown portability check" -ForegroundColor Cyan
        cargo check --workspace --lib --target wasm32-unknown-unknown
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

        Write-Host "==> 5. cargo test --release --workspace" -ForegroundColor Cyan
        cargo test --release --workspace
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

        Write-Host "==> 6. File size cap check (< 1000 LOC)" -ForegroundColor Cyan
        $oversized = Get-ChildItem -Path "$Root\crates", "$Root\python" -Recurse -Include *.rs, *.py |
            ForEach-Object {
                $lines = (Get-Content $_.FullName | Measure-Object -Line).Lines
                if ($lines -ge 1000) { "$($_.FullName): $lines lines" }
            }
        if ($oversized) {
            Write-Error "Files exceeding 1000 LOC cap:`n$($oversized -join "`n")"
            exit 1
        }
    } else {
        Write-Host "==> Workspace has no crates yet; Rust checks skipped." -ForegroundColor Yellow
    }

    Write-Host "ALL CHECKS PASSED." -ForegroundColor Green
} finally {
    Pop-Location
}
