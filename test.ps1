param(
    [string]$De4dot = "$PSScriptRoot/Release/net10.0/win-x64/de4dot.exe",
    [string]$Ilasm = "$env:WINDIR/Microsoft.NET/Framework64/v4.0.30319/ilasm.exe",
    [string]$Ildasm = "${env:ProgramFiles(x86)}/Microsoft SDKs/Windows/v10.0A/bin/NETFX 4.8 Tools/x64/ildasm.exe"
)
$ErrorActionPreference = 'Stop'

# Compare the IL stream, including wrapped call signatures. Ignore generated
# module identifiers, tool banners, addresses and line wrapping.
function Get-InstructionListing([string]$Path) {
    $body = Get-Content -LiteralPath $Path -Raw
    $instructions = [regex]::Matches($body, '(?m)^[ \t]*IL_[0-9a-fA-F]+:.*(?:\r?\n[ \t]+(?![ \t]|IL_|\}|//)\S.*)*')
    if (!$instructions.Count) { throw "No IL instructions in $Path" }
    foreach ($instruction in $instructions) {
        $instruction.Value.Trim() -replace '\s+', ' '
    }
}

$dir = Join-Path $PSScriptRoot 'obj/tests/samples/inlining'
New-Item -ItemType Directory -Force -Path $dir | Out-Null
$fixtures = Get-ChildItem "$PSScriptRoot/tests/samples/inlining/*.il" -Exclude '*.cleaned.il'
if (!$fixtures) { throw 'No inlining fixtures found' }
foreach ($file in $fixtures) {
    $base = Join-Path $dir $file.BaseName
    & $Ilasm /DLL /QUIET $file.FullName "/OUTPUT=$base.dll"
    if ($LASTEXITCODE) { throw "Assembly failed for $file" }
    & $De4dot "$base.dll" -o "$base.cleaned.dll"
    if ($LASTEXITCODE) { throw "Cleanup failed for $file" }
    & $Ildasm "$base.cleaned.dll" "/OUT=$base.cleaned.il"
    if ($LASTEXITCODE) { throw "Disassembly failed for $file" }

    $expected = Get-InstructionListing (Join-Path $file.DirectoryName "$($file.BaseName).cleaned.il")
    $actual = Get-InstructionListing "$base.cleaned.il"
    $diff = Compare-Object $expected $actual -SyncWindow 0 -CaseSensitive
    if ($diff) {
        $diff | Format-Table -AutoSize | Out-Host
        throw "IL mismatch for $file"
    }
    Write-Host "Passed $($file.BaseName)"
}
