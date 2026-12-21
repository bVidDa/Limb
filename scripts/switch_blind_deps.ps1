param(
    [Parameter(Mandatory = $true)]
    [ValidateSet("local", "github")]
    [string]$Mode,
    [string]$BlindTag = "v3.2.1"
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $PSScriptRoot
$Manifest = Join-Path (Join-Path (Join-Path $Root "crates") "limb-blind") "Cargo.toml"
$Text = [System.IO.File]::ReadAllText($Manifest)

foreach ($crate in @("blind-bigint", "blind-codec", "blind-ir", "blind-core")) {
    if ($Mode -eq "github") {
        $replacement = "$crate = { git = `"https://github.com/bVidDa/Blind`", tag = `"$BlindTag`" }"
    } else {
        $replacement = "$crate = { path = `"../../../Blind/crates/$crate`" }"
    }
    $pattern = "(?m)^$crate\s*=\s*\{[^\r\n]+\}$"
    if ($Text -notmatch $pattern) {
        throw "Could not find dependency line for $crate in $Manifest"
    }
    $Text = [regex]::Replace($Text, $pattern, $replacement)
}

[System.IO.File]::WriteAllText($Manifest, $Text)
Write-Host "Updated $Manifest to Mode=$Mode (BlindTag=$BlindTag)." -ForegroundColor Green
