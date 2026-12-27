function Install-Emd {
    $ErrorActionPreference = 'Stop'
    Set-StrictMode -Version Latest
    $ProgressPreference = 'SilentlyContinue'
    [Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12
    Add-Type -AssemblyName System.Net.Http

    function Assert-SecureBaseUrl([string]$Base) {
        $uri = $null
        if (-not [Uri]::TryCreate($Base, [UriKind]::Absolute, [ref]$uri) -or -not $uri.Host) {
            throw 'EMD_BASE_URL must be an absolute URL with a host'
        }
        if ($uri.UserInfo) {
            throw 'EMD_BASE_URL must not contain credentials'
        }
        if ($uri.Query -or $uri.Fragment) {
            throw 'EMD_BASE_URL must not contain a query or fragment'
        }
        if ($uri.Scheme -ne 'https' -and -not ($uri.Scheme -eq 'http' -and $uri.IsLoopback)) {
            throw 'EMD_BASE_URL must use https unless the host is loopback'
        }
    }

    function Resolve-ReleaseTag([string]$Base) {
        if ($env:EMD_VERSION) {
            $tag = 'v' + $env:EMD_VERSION.TrimStart('v')
        } else {
            $handler = New-Object System.Net.Http.HttpClientHandler
            $handler.AllowAutoRedirect = $false
            $client = New-Object System.Net.Http.HttpClient($handler)
            try {
                $resp = $client.GetAsync("$Base/releases/latest").GetAwaiter().GetResult()
                $loc = $resp.Headers.Location
                if (-not $loc) {
                    throw "cannot resolve latest release redirect from $Base/releases/latest"
                }
                $tag = $loc.OriginalString.TrimEnd('/').Split('/')[-1]
            } finally {
                $client.Dispose()
                $handler.Dispose()
            }
        }
        if ($tag -notmatch '^v\d+\.\d+\.\d+(-[0-9A-Za-z.-]+)?$') {
            throw "cannot resolve a release version from '$tag'"
        }
        $tag
    }

    function Invoke-AssetDownload([string]$Base, [string]$Url, [string]$OutPath) {
        $handler = New-Object System.Net.Http.HttpClientHandler
        $handler.AllowAutoRedirect = $true
        $client = New-Object System.Net.Http.HttpClient($handler)
        try {
            $resp = $client.GetAsync($Url).GetAwaiter().GetResult()
            $code = [int]$resp.StatusCode
            if ($Base.StartsWith('https://', [StringComparison]::OrdinalIgnoreCase)) {
                if ($resp.RequestMessage.RequestUri.Scheme -ne 'https') {
                    throw "refusing insecure redirect for $Url"
                }
            }
            if ($code -eq 200) {
                $bytes = $resp.Content.ReadAsByteArrayAsync().GetAwaiter().GetResult()
                [IO.File]::WriteAllBytes($OutPath, $bytes)
            }
            return $code
        } finally {
            $client.Dispose()
            $handler.Dispose()
        }
    }

    function Select-ExpectedDigest([string]$SumPath, [string]$ArchiveName, [string]$Mode) {
        $rawText = [IO.File]::ReadAllText($SumPath)
        $lines = @($rawText -split '[\r\n]+' | Where-Object { $_.Trim() })
        if ($lines.Count -eq 0) {
            throw "empty checksum file $([IO.Path]::GetFileName($SumPath))"
        }
        $matched = $null
        foreach ($line in $lines) {
            if ($line.Trim() -notmatch '^([0-9A-Fa-f]{64})\s+\*?(\S+)$') {
                throw "invalid checksum format in $([IO.Path]::GetFileName($SumPath))"
            }
            $digest = $Matches[1].ToLowerInvariant()
            $named = $Matches[2]
            if ($Mode -eq 'single' -and $named -cne $ArchiveName) {
                throw "checksum file $([IO.Path]::GetFileName($SumPath)) names '$named', expected '$ArchiveName'"
            }
            if ($named -ceq $ArchiveName) {
                if ($matched) {
                    throw "duplicate checksum entry for $ArchiveName in $([IO.Path]::GetFileName($SumPath))"
                }
                $matched = $digest
            }
        }
        if (-not $matched) {
            throw "missing checksum entry for $ArchiveName in $([IO.Path]::GetFileName($SumPath))"
        }
        $matched
    }

    function Publish-UserPathChange {
        [Environment]::SetEnvironmentVariable('EMD_PATH_BROADCAST', '1', 'User')
        [Environment]::SetEnvironmentVariable('EMD_PATH_BROADCAST', $null, 'User')
    }

    if ([Environment]::OSVersion.Platform -ne 'Win32NT') {
        throw 'install.ps1 supports Windows only; use install.sh on Linux, macOS, and FreeBSD'
    }

    $rawBase = if ($env:EMD_BASE_URL) { $env:EMD_BASE_URL } else { 'https://github.com/gosuda/elegant-mermaid' }
    Assert-SecureBaseUrl $rawBase
    $base = $rawBase.TrimEnd('/')
    $installDir = if ($env:EMD_INSTALL_DIR) { $env:EMD_INSTALL_DIR } else { Join-Path $HOME '.local\bin' }
    $installDir = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($installDir)
    $machine = if ($env:PROCESSOR_ARCHITEW6432) { $env:PROCESSOR_ARCHITEW6432 } else { $env:PROCESSOR_ARCHITECTURE }
    $target = switch ($machine) {
        'AMD64' { 'x86_64-pc-windows-msvc' }
        'ARM64' { 'aarch64-pc-windows-msvc' }
        default { throw "unsupported architecture $machine" }
    }

    $tag = Resolve-ReleaseTag $base
    $pkgName = "emd-$tag-$target"
    $archive = "$pkgName.zip"
    $work = Join-Path ([IO.Path]::GetTempPath()) ([IO.Path]::GetRandomFileName())
    New-Item -ItemType Directory -Path $work | Out-Null

    try {
        Write-Host "Downloading $archive ($tag)"
        $archivePath = Join-Path $work $archive
        $archiveCode = Invoke-AssetDownload $base "$base/releases/download/$tag/$archive" $archivePath
        if ($archiveCode -ne 200) {
            throw "download failed ($archiveCode): $base/releases/download/$tag/$archive"
        }

        $singleSumPath = "$archivePath.sha256"
        $sumCode = Invoke-AssetDownload $base "$base/releases/download/$tag/$archive.sha256" $singleSumPath
        if ($sumCode -eq 200) {
            $expected = Select-ExpectedDigest $singleSumPath $archive 'single'
        } elseif ($sumCode -eq 404) {
            $manifestPath = Join-Path $work 'SHA256SUMS'
            $manifestCode = Invoke-AssetDownload $base "$base/releases/download/$tag/SHA256SUMS" $manifestPath
            if ($manifestCode -ne 200) {
                throw "download failed ($manifestCode): $base/releases/download/$tag/SHA256SUMS"
            }
            $expected = Select-ExpectedDigest $manifestPath $archive 'manifest'
        } else {
            throw "download failed ($sumCode): $base/releases/download/$tag/$archive.sha256"
        }

        $actual = (Get-FileHash -Algorithm SHA256 -Path $archivePath).Hash.ToLowerInvariant()
        if ($actual -ne $expected) {
            throw "checksum mismatch for ${archive}: expected '$expected', got '$actual'"
        }

        Expand-Archive -Path $archivePath -DestinationPath $work -Force
        $extractedExe = Join-Path (Join-Path $work $pkgName) 'emd.exe'
        if (-not (Test-Path -LiteralPath $extractedExe -PathType Leaf)) {
            throw "missing $pkgName\emd.exe inside $archive"
        }

        New-Item -ItemType Directory -Force -Path $installDir | Out-Null
        $binary = Join-Path $installDir 'emd.exe'
        if (Test-Path -LiteralPath $binary -PathType Container) {
            throw "destination $binary is a directory"
        }

        $staged = Join-Path $installDir ".emd.$PID.$([IO.Path]::GetRandomFileName()).exe"
        try {
            Copy-Item -LiteralPath $extractedExe -Destination $staged -Force
            $want = "emd $($tag.TrimStart('v'))"
            $report = (& $staged --version) -join ''
            if ($LASTEXITCODE -ne 0) {
                throw 'the downloaded binary does not run on this system'
            }
            if ($report.Trim() -ne $want) {
                throw "the downloaded binary reports '$($report.Trim())', want '$want'"
            }
            Move-Item -LiteralPath $staged -Destination $binary -Force
        } finally {
            if (Test-Path -LiteralPath $staged) {
                Remove-Item -Force -LiteralPath $staged -ErrorAction SilentlyContinue
            }
        }

        $installed = (& $binary --version) -join ''
        if ($LASTEXITCODE -ne 0 -or $installed.Trim() -ne $want) {
            throw "the installed binary reports '$($installed.Trim())', want '$want'"
        }
    } finally {
        Remove-Item -Recurse -Force -LiteralPath $work -ErrorAction SilentlyContinue
    }

    Write-Host "Installed emd to $binary"

    if (-not $env:EMD_NO_MODIFY_PATH) {
        $environmentKey = [Microsoft.Win32.Registry]::CurrentUser.OpenSubKey('Environment', $true)
        try {
            $hasPath = $environmentKey.GetValueNames() -contains 'Path'
            $userPath = [string]$environmentKey.GetValue('Path', '', [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
            if (($userPath -split ';') -notcontains $installDir) {
                $kind = if ($hasPath) { $environmentKey.GetValueKind('Path') } else { [Microsoft.Win32.RegistryValueKind]::ExpandString }
                $updated = (@($installDir, $userPath) | Where-Object { $_ }) -join ';'
                $environmentKey.SetValue('Path', $updated, $kind)
                Publish-UserPathChange
                Write-Host "Added $installDir to your user PATH. Open a new terminal to use emd."
            }
        } finally {
            $environmentKey.Close()
        }
        if (($env:Path -split ';') -notcontains $installDir) {
            $env:Path = "$installDir;$env:Path"
        }
    }
}

Install-Emd
