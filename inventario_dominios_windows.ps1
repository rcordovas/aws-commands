#Requires -Version 5.1
<#
Inventario web para Windows Server / Windows PowerShell 5.1+.
No instala software, modifica IIS, servicios ni firewall.
CSV: Dominio, HTTP/HTTPS, Destino DNS, Tecnología, Backend / Contenedor, Validación EC2.
HTTPS valida el certificado; GET sin credenciales, sin redirecciones y con marcador único.
-Route53 requiere AWS CLI y permisos ListHostedZones / ListResourceRecordSets.
#>
[CmdletBinding()]
param(
    [ValidateRange(1,200000)][int]$Lines = 10000,
    [ValidateRange(1,200)][int]$MaxMB = 8,
    [ValidateRange(1,300)][int]$MaxFiles = 60,
    [ValidateRange(0,300)][int]$LogWait = 30,
    [ValidateRange(1,30)][int]$HttpTimeout = 4,
    [ValidateRange(1,512)][int]$MaxPorts = 128,
    [string[]]$ConfigDir = @(),
    [string[]]$LogDir = @(),
    [string[]]$InstanceIP = @(),
    [string]$OutputFile,
    [switch]$Route53,
    [switch]$NoDocker,
    [switch]$NoHttpCheck
)
$ErrorActionPreference = 'Stop'
$domains = @{}
$bindings = New-Object System.Collections.ArrayList
$logRoots = New-Object System.Collections.ArrayList
$containers = New-Object System.Collections.ArrayList
$dockerPorts = New-Object System.Collections.ArrayList
$probeOwners = @{}
$hits = @{}
$results = New-Object System.Collections.ArrayList
$localIPs = @('127.0.0.1','::1')
$epoch = [DateTime]::UtcNow.ToString('yyyy-MM-ddTHH:mm:ssZ')
$blockedPorts = @(21,22,23,25,53,67,68,110,111,123,135,137,138,139,143,161,389,445,465,514,587,636,993,995,1433,1521,2049,2375,2376,3306,3389,5432,5672,5985,5986,6379,9042,9092,11211,27017,27018,27019)
$commonPorts = @(80,81,443,4443,3000,3010,3020,4000,5000,5001,5173,7000,8000,8008,8080,8081,8082,8088,8090,8443,8765,8770,8888,9000,9090,9443,10443)
$tlsPorts = @(443,4443,8443,9443,10443)
function Write-Diagnostic([string]$Text) { [Console]::Error.WriteLine($Text) }
function Normalize-Domain([string]$Value) {
    if ([string]::IsNullOrWhiteSpace($Value)) { return }
    $v = $Value.Trim().Trim('"',"'").ToLowerInvariant()
    if ($v -match '^https?://') { try { $v = ([uri]$v).DnsSafeHost } catch { return } }
    $v = ($v -replace ':\d+$','').TrimEnd('.')
    if ($v -match '^(\*\.)?(?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z](?:[a-z0-9-]{0,61}[a-z0-9])?$' -and $v.Length -le 253) { return $v }
}
function Add-Domain([string]$Value,[string]$Tech,[string]$Backend='') {
    $d = Normalize-Domain $Value
    if (-not $d) { return }
    if (-not $domains.ContainsKey($d)) { $domains[$d] = @{ Tech=@{}; Backends=@{} } }
    $domains[$d].Tech[$Tech] = $true
    if ($Backend) { $domains[$d].Backends[$Backend] = $true }
}
function Add-LogRoot([string]$Path,[string]$Tech) {
    if (-not $Path) { return }
    $p = [Environment]::ExpandEnvironmentVariables($Path.Trim('"'))
    if (Test-Path -LiteralPath $p -PathType Container) {
        if (-not @($logRoots | Where-Object {$_.Path -eq $p -and $_.Tech -eq $Tech}).Count) {
            [void]$logRoots.Add([pscustomobject]@{Path=$p;Tech=$Tech})
        }
    }
}
function Add-Binding([string]$Domain,[string]$Address,[int]$Port,[string]$Scheme,[string]$Tech,[string]$Backend) {
    if ($Port -lt 1 -or $Port -gt 65535 -or $Scheme -notin @('http','https')) { return }
    $d = Normalize-Domain $Domain
    if ($d) { Add-Domain $d $Tech $Backend }
    [void]$bindings.Add([pscustomobject]@{Domain=$d;Address=$Address.Trim('[',']');Port=$Port;Scheme=$Scheme;Tech=$Tech;Backend=$Backend})
}
# IIS: configuración de bindings y carpetas reales de logs por sitio.
$iisPath = Join-Path $env:SystemRoot 'System32\inetsrv\config\applicationHost.config'
$nativePath = Join-Path $env:SystemRoot 'Sysnative\inetsrv\config\applicationHost.config'
if (Test-Path -LiteralPath $nativePath -PathType Leaf) { $iisPath = $nativePath }
if (Test-Path -LiteralPath $iisPath -PathType Leaf) {
    try {
        $xml = New-Object System.Xml.XmlDocument
        $xml.XmlResolver = $null
        $xml.Load($iisPath)
        $sites = $xml.SelectSingleNode('/configuration/system.applicationHost/sites')
        $defaultLog = Join-Path $env:SystemDrive 'inetpub\logs\LogFiles'
        $defaultNode = $sites.SelectSingleNode('siteDefaults/logFile')
        if ($defaultNode -and $defaultNode.GetAttribute('directory')) { $defaultLog = [Environment]::ExpandEnvironmentVariables($defaultNode.GetAttribute('directory')) }
        foreach ($site in $sites.SelectNodes('site')) {
            $siteName = $site.GetAttribute('name')
            $siteID = $site.GetAttribute('id')
            $log = $site.SelectSingleNode('logFile')
            $logBase = $defaultLog
            if ($log -and $log.GetAttribute('directory')) { $logBase = [Environment]::ExpandEnvironmentVariables($log.GetAttribute('directory')) }
            Add-LogRoot (Join-Path $logBase ('W3SVC'+$siteID)) 'IIS'
            $webRoot = $site.SelectSingleNode("application[@path='/']/virtualDirectory[@path='/']")
            $description = 'IIS: '+$siteName
            if ($webRoot -and $webRoot.GetAttribute('physicalPath')) {
                $description += ' ('+[Environment]::ExpandEnvironmentVariables($webRoot.GetAttribute('physicalPath'))+')'
            }
            foreach ($b in $site.SelectNodes('bindings/binding')) {
                $protocol = $b.GetAttribute('protocol')
                if ($protocol -notin @('http','https')) { continue }
                if ($b.GetAttribute('bindingInformation') -match '^(.*):(\d+):(.*)$') {
                    $address=$Matches[1]; $port=[int]$Matches[2]; $name=$Matches[3]
                    Add-Binding $name $address $port $protocol 'IIS' ($description+'; puerto '+$port)
                }
            }
        }
        Add-LogRoot $defaultLog 'IIS'
        $central=$sites.ParentNode.SelectSingleNode('log/centralW3CLogFile')
        if ($central -and $central.GetAttribute('directory')) { Add-LogRoot $central.GetAttribute('directory') 'IIS' }
    } catch { Write-Diagnostic ('IIS: '+$_.Exception.Message) }
}
# Nginx, Apache y Tomcat: archivos de configuración en rutas habituales y adicionales.
$roots = New-Object System.Collections.ArrayList
foreach ($p in @('C:\nginx','C:\Apache24','C:\Apache2','C:\xampp\apache','C:\Tomcat','C:\Program Files\Apache Software Foundation')+$ConfigDir) {
    if (Test-Path -LiteralPath $p -PathType Container) { [void]$roots.Add($p) }
}
foreach ($p in @('nginx','httpd','apache','tomcat*')) {
    foreach ($proc in @(Get-Process -Name $p -ErrorAction SilentlyContinue)) {
        try { if ($proc.Path) { [void]$roots.Add((Split-Path -Parent $proc.Path)) } } catch {}
    }
}
foreach ($root in @($roots | Sort-Object -Unique)) {
    $folders = @($root,(Join-Path $root 'conf'),(Join-Path $root 'conf\extra'),(Join-Path $root 'conf.d'),(Join-Path $root 'sites-enabled'))
    if ((Split-Path $root -Leaf) -eq 'bin') { $folders += @((Join-Path (Split-Path $root -Parent) 'conf'),(Join-Path (Split-Path $root -Parent) 'conf\extra')) }
    foreach ($folder in $folders | Sort-Object -Unique) {
        if (-not (Test-Path -LiteralPath $folder -PathType Container)) { continue }
        foreach ($f in @(Get-ChildItem -LiteralPath $folder -File -ErrorAction SilentlyContinue | Where-Object {$_.Name -match '\.(conf|cfg)$|^server\.xml$|^Caddyfile$' -and $_.Length -le 2MB} | Select-Object -First 100)) {
            try {
                $s = [IO.File]::ReadAllText($f.FullName)
                if ($s -match '(?im)^\s*server_name\s+') {
                    foreach ($m in [regex]::Matches($s,'(?im)^\s*server_name\s+([^;#]+);')) {
                        foreach ($n in ($m.Groups[1].Value -split '\s+')) { Add-Domain $n 'Nginx' }
                    }
                    Add-LogRoot (Join-Path $root 'logs') 'Nginx'
                }
                if ($s -match '(?im)^\s*Server(?:Name|Alias)\s+') {
                    foreach ($m in [regex]::Matches($s,'(?im)^\s*Server(?:Name|Alias)\s+([^\r\n#]+)')) {
                        foreach ($n in ($m.Groups[1].Value -split '\s+')) { Add-Domain $n 'Apache' }
                    }
                    Add-LogRoot (Join-Path $root 'logs') 'Apache'
                    if ((Split-Path $root -Leaf) -eq 'bin') { Add-LogRoot (Join-Path (Split-Path $root -Parent) 'logs') 'Apache' }
                }
                if ($f.Name -eq 'server.xml') {
                    $tx = New-Object System.Xml.XmlDocument; $tx.XmlResolver=$null; $tx.LoadXml($s)
                    foreach ($h in $tx.SelectNodes('//Host')) {
                        Add-Domain $h.GetAttribute('name') 'Tomcat'
                        foreach ($al in $h.SelectNodes('Alias')) { Add-Domain $al.InnerText 'Tomcat' }
                    }
                    Add-LogRoot (Join-Path $root 'logs') 'Tomcat'
                    if ((Split-Path $root -Leaf) -eq 'bin') { Add-LogRoot (Join-Path (Split-Path $root -Parent) 'logs') 'Tomcat' }
                }
            } catch { Write-Diagnostic ('Configuracion no leida: '+$f.FullName) }
        }
    }
}
foreach ($p in $LogDir) { Add-LogRoot $p 'Web' }

# Docker: metadatos de contenedores activos, puertos publicados y dominios declarados.
$dockerCmd = Get-Command docker.exe -ErrorAction SilentlyContinue
if (-not $dockerCmd) { $dockerCmd = Get-Command docker -ErrorAction SilentlyContinue }
if (-not $NoDocker -and $dockerCmd) {
    try {
        foreach ($cid in @(& $dockerCmd.Source ps -q --no-trunc 2>$null | Select-Object -First $MaxFiles)) {
            if ($cid -notmatch '^[a-f0-9]{12,64}$') { continue }
            $obj = @((& $dockerCmd.Source inspect $cid 2>$null | Out-String | ConvertFrom-Json))[0]
            if (-not $obj.State.Running) { continue }
            $name = ([string]$obj.Name).TrimStart('/')
            $image = [string]$obj.Config.Image
            $excluded = $image -match '(?i)(^|[/_.:-])(mongo(?:db)?|postgres(?:ql)?|mysql|mariadb|redis|memcached|rabbitmq|kafka)([/_.:-]|$)'
            [void]$containers.Add([pscustomobject]@{ID=$cid;Name=$name})
            $appDomains = @{}
            foreach ($entry in @($obj.Config.Env)) {
                if ($entry -match '^(VIRTUAL_HOST|APP_DOMAIN|PUBLIC_DOMAIN|SITE_DOMAIN|SERVER_NAME|PUBLIC_HOST|APP_URL|SITE_URL|PUBLIC_URL|ALLOWED_HOSTS|DOMAIN_NAME)=(.+)$') {
                    foreach ($v in ($Matches[2] -split '[,\s]+')) {
                        $d = Normalize-Domain $v
                        if ($d) { $appDomains[$d]=$true; Add-Domain $d 'Docker' ('Docker: '+$name) }
                    }
                }
            }
            if ($obj.Config.Labels) {
                foreach ($label in $obj.Config.Labels.PSObject.Properties) {
                    if ($label.Name -match '^traefik\..*\.rule$') {
                        foreach ($m in [regex]::Matches([string]$label.Value,'(?i)Host\s*\(\s*[`"\x27]([^"`\x27]+)')) {
                            $d = Normalize-Domain $m.Groups[1].Value
                            if ($d) {$appDomains[$d]=$true; Add-Domain $d 'Docker' ('Docker: '+$name)}
                        }
                    }
                }
            }
            if ($obj.NetworkSettings.Ports) {
                foreach ($prop in $obj.NetworkSettings.Ports.PSObject.Properties) {
                    if ($prop.Name -notmatch '^(\d+)/tcp$') { continue }
                    $cp=[int]$Matches[1]
                    if ($cp -in $blockedPorts -or ($excluded -and $cp -notin $commonPorts)) { continue }
                    foreach ($b in @($prop.Value)) {
                        if (-not $b -or -not $b.HostPort) { continue }
                        $hp=[int]$b.HostPort
                        if ($hp -lt 1 -or $hp -gt 65535) { continue }
                        $addr=[string]$b.HostIp; if (-not $addr) {$addr='0.0.0.0'}
                        $scheme='http'; if ($cp -in $tlsPorts -or $hp -in $tlsPorts) {$scheme='https'}
                        $desc='Docker: '+$name+' ('+$addr+':'+$hp+' -> '+$cp+')'
                        [void]$dockerPorts.Add([pscustomobject]@{Name=$name;Port=$hp;Address=$addr;Scheme=$scheme;Backend=$desc;Domains=@($appDomains.Keys)})
                        foreach ($d in $appDomains.Keys) {Add-Binding $d $addr $hp $scheme 'Docker' $desc}
                    }
                }
            }
        }
    } catch { Write-Diagnostic ('Docker: '+$_.Exception.Message) }
}

# Direcciones locales; IMDSv2 solo para IPs propias (nunca credenciales).
foreach ($nic in [System.Net.NetworkInformation.NetworkInterface]::GetAllNetworkInterfaces()) {
    foreach ($a in $nic.GetIPProperties().UnicastAddresses) {
        $localIPs += $a.Address.ToString().Split('%')[0]
    }
}
$localIPs = @($localIPs | Sort-Object -Unique)
$instanceIPs = @($localIPs)+$InstanceIP
if (-not $NoHttpCheck) {
    try {
        $tok = Invoke-WebRequest -UseBasicParsing -Method Put -Uri 'http://169.254.169.254/latest/api/token' -Headers @{'X-aws-ec2-metadata-token-ttl-seconds'='60'} -TimeoutSec 2
        $hdr = @{'X-aws-ec2-metadata-token'=[string]$tok.Content}
        foreach ($key in @('local-ipv4','public-ipv4')) {
            try { $r=Invoke-WebRequest -UseBasicParsing -Uri ('http://169.254.169.254/latest/meta-data/'+$key) -Headers $hdr -TimeoutSec 2; $instanceIPs += ([string]$r.Content).Trim() } catch {}
        }
    } catch {}
}
function Is-SafeIP([string]$Value) {
    $ip=$null
    if (-not [Net.IPAddress]::TryParse($Value,[ref]$ip)) { return $false }
    if ($ip.IsIPv4MappedToIPv6) { $ip=$ip.MapToIPv4() }
    if ($ip.AddressFamily -eq [Net.Sockets.AddressFamily]::InterNetwork) {
        $b=$ip.GetAddressBytes()
        return ($b[0] -ne 0 -and $b[0] -lt 224 -and -not ($b[0] -eq 169 -and $b[1] -eq 254) -and $ip.ToString() -ne '100.100.100.200' -and $ip.ToString() -ne '192.0.0.192')
    }
    return (-not $ip.IsIPv6LinkLocal -and -not $ip.IsIPv6Multicast -and $ip.ToString() -notin @('::','fd00:ec2::254'))
}
function Local-Address([string]$Address) {
    $a=$Address.Trim('[',']')
    if ($a -in @('','*','0.0.0.0')) {return '127.0.0.1'}
    if ($a -eq '::') {return '::1'}
    if ($a -in $localIPs -and (Is-SafeIP $a)) {return $a}
}
# GET fijando la IP, Host y SNI. Sin seguir redirecciones o leer contenido.
function Invoke-Probe([string]$Domain,[string]$Address,[int]$Port,[string]$Scheme,[string]$Token) {
    if (-not (Is-SafeIP $Address)) { return 'DESTINO_BLOQUEADO' }
    $client=$null; $stream=$null; $stage='TCP'
    try {
        $ip=[Net.IPAddress]::Parse($Address)
        $client=[Net.Sockets.TcpClient]::new($ip.AddressFamily)
        $task=$client.ConnectAsync($ip,$Port)
        if (-not $task.Wait($HttpTimeout*1000)) { return 'TIMEOUT' }
        $client.ReceiveTimeout=$HttpTimeout*1000; $client.SendTimeout=$HttpTimeout*1000
        $stream=$client.GetStream(); $stream.ReadTimeout=$HttpTimeout*1000; $stream.WriteTimeout=$HttpTimeout*1000
        if ($Scheme -eq 'https') {
            $stage='TLS'
            $ssl=[Net.Security.SslStream]::new($stream,$false)
            $stream=$ssl
            $tlsTask=$ssl.AuthenticateAsClientAsync($Domain)
            if (-not $tlsTask.Wait($HttpTimeout*1000)) {return 'TIMEOUT_TLS'}
        }
        $stage='HTTP'
        $header="GET /?probe_id=$Token HTTP/1.1`r`nHost: $Domain`r`nUser-Agent: Inventario-Dominios-Windows/1.0 probe_id=$Token`r`nAccept: */*`r`nCache-Control: no-cache`r`nConnection: close`r`n`r`n"
        $bytes=[Text.Encoding]::ASCII.GetBytes($header)
        $stream.Write($bytes,0,$bytes.Length); $stream.Flush()
        $line=New-Object Text.StringBuilder
        for ($i=0;$i -lt 4096;$i++) {
            $v=$stream.ReadByte(); if ($v -lt 0 -or $v -eq 10) {break}
            [void]$line.Append([char]$v)
        }
        if ($line.ToString() -match '^HTTP/\d(?:\.\d)?\s+([1-5]\d{2})(?:\s|$)') {return $Matches[1]}
        return 'SIN_RESPUESTA_HTTP'
    } catch {
        if ($stage -eq 'TLS') {return 'ERROR_TLS/CERTIFICADO'}
        if ($_.Exception.ToString() -match '(?i)timed out|timeout|tiempo de espera') {return 'TIMEOUT'}
        return 'SIN_RESPUESTA_HTTP'
    } finally {
        if ($stream) {try {$stream.Dispose()} catch {}}
        if ($client) {$client.Close()}
    }
}

# Lectura de archivos compartidos por IIS, limitada a los últimos bytes y líneas.
function Get-LogFiles {
    $seen=@{}
    $files=foreach ($lr in $logRoots) {
        foreach ($f in @(Get-ChildItem -LiteralPath $lr.Path -File -Recurse -ErrorAction SilentlyContinue | Where-Object {$_.Name -match '(?i)^u_ex.*\.log$|access|request|\.log$' -and $_.Name -notmatch '(?i)error|debug|stderr'} | Sort-Object LastWriteTimeUtc -Descending | Select-Object -First $MaxFiles)) {
            if (-not $seen.ContainsKey($f.FullName)) {$seen[$f.FullName]=$true; [pscustomobject]@{File=$f;Tech=$lr.Tech}}
        }
    }
    return @($files | Sort-Object {$_.File.LastWriteTimeUtc} -Descending | Select-Object -First $MaxFiles)
}
function Read-LogTail([string]$Path) {
    $fs=$null
    try {
        $fs=[IO.FileStream]::new($Path,[IO.FileMode]::Open,[IO.FileAccess]::Read,([IO.FileShare]::ReadWrite -bor [IO.FileShare]::Delete))
        $size=[int][Math]::Min([long]($MaxMB*1MB),$fs.Length)
        $buf=New-Object byte[] $size
        $offset=$fs.Length-$size
        [void]$fs.Seek($offset,[IO.SeekOrigin]::Begin)
        $n=0; while ($n -lt $size) {$r=$fs.Read($buf,$n,$size-$n); if ($r -le 0) {break}; $n+=$r}
        $s=[Text.Encoding]::UTF8.GetString($buf,0,$n)
        $rows=@($s -split '\r?\n')
        if ($offset -gt 0 -and $rows.Count -gt 0) {$rows=@($rows | Select-Object -Skip 1)}
        return @($rows | Select-Object -Last $Lines)
    } catch {return @()} finally {if ($fs) {$fs.Dispose()}}
}
function Get-W3CFields([string]$Path) {
    $fs=$null; $reader=$null
    try {
        $fs=[IO.FileStream]::new($Path,[IO.FileMode]::Open,[IO.FileAccess]::Read,([IO.FileShare]::ReadWrite -bor [IO.FileShare]::Delete))
        $reader=[IO.StreamReader]::new($fs)
        for ($i=0;$i -lt 30 -and -not $reader.EndOfStream;$i++) {
            $line=$reader.ReadLine()
            if ($line -match '^#Fields:\s+(.+)$') {return ($Matches[1] -split '\s+')}
            if ($line -notmatch '^#') {break}
        }
    } catch {} finally {if ($reader) {$reader.Dispose()} elseif ($fs) {$fs.Dispose()}}
}
# Descubrir cs-host cuando el logging IIS lo incluye o Host explícito en otros logs.
foreach ($lf in @(Get-LogFiles)) {
    $fields=@(Get-W3CFields $lf.File.FullName)
    $hostIndex=[Array]::IndexOf([string[]]$fields,'cs-host')
    foreach ($line in @(Read-LogTail $lf.File.FullName)) {
        if ($line -match '^#Fields:\s+(.+)$') {$fields=@($Matches[1] -split '\s+');$hostIndex=[Array]::IndexOf([string[]]$fields,'cs-host'); continue}
        if ($line.StartsWith('#')) {continue}
        if ($hostIndex -ge 0) {
            $vals=$line -split '\s+'
            if ($vals.Count -gt $hostIndex) {Add-Domain $vals[$hostIndex] $lf.Tech}
        } elseif ($line -match '(?i)(?:^|[\s;,])(?:host|http_host|vhost|server_name)\s*[:=]\s*["\x27]?([^"\x27\s;,]+)') {Add-Domain $Matches[1] $lf.Tech}
    }
}
# Ruta DNS opcional usando AWS CLI, sin permisos adicionales en el SO.
$routeRecords=@{}
if ($Route53 -and -not $NoHttpCheck) {
    $aws=Get-Command aws.exe -ErrorAction SilentlyContinue
    if (-not $aws) {$aws=Get-Command aws -ErrorAction SilentlyContinue}
    if ($aws) {
        try {
            $zones=(& $aws.Source route53 list-hosted-zones --output json 2>$null | Out-String | ConvertFrom-Json).HostedZones
            foreach ($zone in @($zones)) {
                $zn=([string]$zone.Name).TrimEnd('.')
                if (-not @($domains.Keys | Where-Object {$_ -eq $zn -or $_.EndsWith('.'+$zn)}).Count) {continue}
                $recs=(& $aws.Source route53 list-resource-record-sets --hosted-zone-id $zone.Id --output json 2>$null | Out-String | ConvertFrom-Json).ResourceRecordSets
                foreach ($rec in @($recs)) {
                    if ($rec.Type -notin @('A','AAAA','CNAME')) {continue}
                    $d=Normalize-Domain $rec.Name
                    if (-not $d) {continue}
                    $targets=@()
                    if ($rec.AliasTarget) {$targets+= $rec.AliasTarget.DNSName}
                    elseif ($rec.Type -eq 'CNAME') {$targets+=@($rec.ResourceRecords | ForEach-Object {$_.Value})}
                    if ($targets.Count) {$routeRecords[$d]=@($routeRecords[$d])+@($targets | Where-Object {$_} | ForEach-Object {([string]$_).TrimEnd('.').ToLowerInvariant()})}
                }
            }
        } catch {Write-Diagnostic 'Route 53: consulta no disponible; se utiliza DNS.'}
    } else {Write-Diagnostic 'Route 53: AWS CLI no instalado; se utiliza DNS.'}
}
function Is-ELB([string]$Name) {return ($Name -match '(?i)\.elb\.amazonaws\.com(?:\.cn)?$|\.elb\.[a-z0-9-]+\.amazonaws\.com(?:\.cn)?$')}
function Get-DNS([string]$Domain) {
    $ips=@(); $cname=@(); $awsTargets=@()
    if (Get-Command Resolve-DnsName -ErrorAction SilentlyContinue) {
        foreach ($type in @('A','AAAA','CNAME')) {
            try {
                foreach ($r in @(Resolve-DnsName -Name $Domain -Type $type -DnsOnly -QuickTimeout -ErrorAction Stop)) {
                    if ($r.IPAddress) {$ips += [string]$r.IPAddress}
                    if ($r.NameHost) {$cname += ([string]$r.NameHost).TrimEnd('.').ToLowerInvariant()}
                }
            } catch {}
        }
    }
    if (-not $ips.Count) {try {$ips=@([Net.Dns]::GetHostAddresses($Domain) | ForEach-Object {$_.ToString()})} catch {}}
    if (Is-ELB $Domain) {$cname += $Domain}
    $pending=@($Domain); $seen=@{}
    for ($i=0;$i -lt 8 -and $pending.Count;$i++) {
        $next=@()
        foreach ($d in $pending) {
            if ($seen.ContainsKey($d)) {continue}; $seen[$d]=$true
            foreach ($target in @($routeRecords[$d] | Where-Object {$_})) {$awsTargets+=$target; $next+=$target}
        }
        $pending=$next
    }
    $elb=@($cname | Where-Object {Is-ELB $_} | Sort-Object -Unique)
    $routeELB=@($awsTargets | Where-Object {Is-ELB $_} | Sort-Object -Unique)
    $ips=@($ips | Sort-Object -Unique)
    $matched=@($ips | Where-Object {$_ -in $instanceIPs})
    $destination='Otro destino'
    if ($elb.Count) {$destination='ELB: '+($elb -join ' | ')}
    elseif (@($cname | Where-Object {$_ -match '\.cloudfront\.net$'}).Count) {$destination='CloudFront'}
    elseif ($routeELB.Count) {$destination='ELB: '+($routeELB -join ' | ')+' (Route53)'}
    elseif (@($awsTargets | Where-Object {$_ -match '\.cloudfront\.net$'}).Count) {$destination='CloudFront (Route53)'}
    elseif (-not $ips.Count) {$destination='Sin DNS'}
    elseif ($matched.Count -eq $ips.Count) {$destination='IP EC2'}
    elseif ($matched.Count) {$destination='Coincidencia parcial'}
    return @{Destination=$destination;IPs=@($ips | Where-Object {Is-SafeIP $_})}
}

# Puertos locales TCP. Los servicios sin dominio se prueban con Host localhost.
$listeners=New-Object System.Collections.ArrayList
if (Get-Command Get-NetTCPConnection -ErrorAction SilentlyContinue) {
    try {
        foreach ($c in @(Get-NetTCPConnection -State Listen -ErrorAction Stop)) {
            [void]$listeners.Add([pscustomobject]@{Address=[string]$c.LocalAddress;Port=[int]$c.LocalPort;PID=[int]$c.OwningProcess})
        }
    } catch {}
}
if (-not $listeners.Count) {
    foreach ($line in @(& netstat.exe -ano -p tcp)) {
        if ($line -match '(?i)LISTENING|ESCUCHANDO' -and $line -match '^\s*TCP\s+(\S+):(\d+)\s+\S+\s+\S+\s+(\d+)\s*$') {
            [void]$listeners.Add([pscustomobject]@{Address=$Matches[1].Trim('[',']');Port=[int]$Matches[2];PID=[int]$Matches[3]})
        }
    }
}
foreach ($b in $dockerPorts) {[void]$listeners.Add([pscustomobject]@{Address=$b.Address;Port=$b.Port;PID=0})}
function New-Probe([string]$Domain,[string]$Address,[int]$Port,[string]$Scheme,[string]$Kind) {
    $token=[Guid]::NewGuid().ToString('N')
    if ($Kind -ne 'Generic') {$probeOwners[$token]=@{Domain=$Domain;Kind=$Kind}}
    return (Invoke-Probe $Domain $Address $Port $Scheme $token)
}
function Try-Addresses([string]$Domain,[string[]]$Addresses,[int]$Port,[string]$Scheme,[string]$Kind) {
    $code='SIN_RESPUESTA_HTTP'
    foreach ($address in @($Addresses | Select-Object -First 4)) {
        $code=New-Probe $Domain $address $Port $Scheme $Kind
        if ($code -match '^\d{3}$') {break}
    }
    return $code
}
$epoch=[DateTime]::UtcNow.ToString('yyyy-MM-ddTHH:mm:ssZ')
foreach ($d in @($domains.Keys | Sort-Object)) {
    if ($NoHttpCheck -or $d.StartsWith('*.')) {
        $status='No consultado'; if ($d.StartsWith('*.')) {$status='Comodin'}
        [void]$results.Add(@{Domain=$d;Codes='NO_PROBADO / NO_PROBADO';DNS=$status;Skip=$true})
        continue
    }
    $dns=Get-DNS $d
    $http='ERROR_DNS/O_DESTINO_BLOQUEADO'; $https=$http
    if ($dns.IPs.Count) {
        $http=Try-Addresses $d $dns.IPs 80 'http' 'Public'
        $https=Try-Addresses $d $dns.IPs 443 'https' 'Public'
    }
    $directSeen=@{}
    $direct=@($bindings | Where-Object {$_.Domain -eq $d -or (-not $_.Domain -and $_.Port -in @(80,443))})
    # Solo bindings configurados o entrada estándar; no probar cada dominio contra todo Docker.
    foreach ($b in @($direct | Select-Object -First 12)) {
        $address=Local-Address $b.Address
        if (-not $address) {continue}
        $key=$address+':'+$b.Port+'/'+$b.Scheme
        if ($directSeen.ContainsKey($key)) {continue};$directSeen[$key]=$true
        $null=New-Probe $d $address $b.Port $b.Scheme 'Direct'
    }
    foreach ($p in @(80,443)) {
        foreach ($l in @($listeners | Where-Object {$_.Port -eq $p} | Select-Object -First 2)) {
            $address=Local-Address $l.Address; if (-not $address) {continue}
            $scheme='http';if ($p -eq 443) {$scheme='https'}
            $key=$address+':'+$p+'/'+$scheme
            if (-not $directSeen.ContainsKey($key)) {$directSeen[$key]=$true;$null=New-Probe $d $address $p $scheme 'Direct'}
        }
    }
    [void]$results.Add(@{Domain=$d;Codes="$http / $https";DNS=$dns.Destination;Skip=$false})
}
# Detectar servicios web sin dominio. No atribuir respuestas genéricas a dominios.
$orphans=New-Object System.Collections.ArrayList
if (-not $NoHttpCheck) {
    $groups=@($listeners | Where-Object {$_.Port -notin $blockedPorts} | Group-Object Port | Sort-Object @{Expression={if ([int]$_.Name -in $commonPorts){0}else{1}}},@{Expression={[int]$_.Name}} | Select-Object -First $MaxPorts)
    foreach ($g in $groups) {
        $port=[int]$g.Name
        foreach ($l in @($g.Group | Sort-Object Address -Unique)) {
            $address=Local-Address $l.Address;if (-not $address) {continue}
            $owned=@($bindings | Where-Object {$_.Domain -and $_.Port -eq $port -and (Local-Address $_.Address) -eq $address})
            if ($owned.Count) {continue}
            $http='NO_PROBADO';$https='NO_PROBADO'
            $first='http';if ($port -in $tlsPorts) {$first='https'}
            if ($first -eq 'http') {
                $http=New-Probe 'localhost' $address $port 'http' 'Generic'
                if ($http -notmatch '^\d{3}$' -or $http -eq '400') {$https=New-Probe 'localhost' $address $port 'https' 'Generic'}
            } else {
                $https=New-Probe 'localhost' $address $port 'https' 'Generic'
                if ($https -notmatch '^\d{3}$') {$http=New-Probe 'localhost' $address $port 'http' 'Generic'}
            }
            if ($http -notmatch '^\d{3}$' -and $https -notmatch '^\d{3}$') {continue}
            $tech='Web';$backend='Puerto '+$port+' ('+$address+')'
            $dp=@($dockerPorts | Where-Object {$_.Port -eq $port -and (Local-Address $_.Address) -eq $address})
            if ($dp.Count) {$tech='Docker';$backend=($dp.Backend | Sort-Object -Unique) -join '; '}
            elseif (@($bindings | Where-Object {$_.Tech -eq 'IIS' -and $_.Port -eq $port -and (Local-Address $_.Address) -eq $address}).Count) {$tech='IIS'}
            elseif ($l.PID -gt 0) {
                $proc=Get-Process -Id $l.PID -ErrorAction SilentlyContinue
                if ($proc) {$tech=$proc.ProcessName}
            }
            [void]$orphans.Add([pscustomobject][ordered]@{Dominio='No identificado';'HTTP/HTTPS'="$http / $https";'Destino DNS'='—';'Tecnología'=$tech;'Backend / Contenedor'=$backend;'Validación EC2'='Por validar'})
        }
    }
}
# Correlacionar únicamente UUID emitidos para dominios, en logs de acceso.
if ($probeOwners.Count) {
    if ($LogWait -gt 0) {Start-Sleep -Seconds $LogWait}
    foreach ($lf in @(Get-LogFiles)) {
        $fields=@(Get-W3CFields $lf.File.FullName)
        $methodIndex=[Array]::IndexOf([string[]]$fields,'cs-method')
        $statusIndex=[Array]::IndexOf([string[]]$fields,'sc-status')
        foreach ($line in @(Read-LogTail $lf.File.FullName)) {
            if ($line -match '^#Fields:\s+(.+)$') {
                $fields=@($Matches[1] -split '\s+')
                $methodIndex=[Array]::IndexOf([string[]]$fields,'cs-method')
                $statusIndex=[Array]::IndexOf([string[]]$fields,'sc-status')
                continue
            }
            if ($line.StartsWith('#')) {continue}
            if ($methodIndex -ge 0 -and $statusIndex -ge 0) {
                $parts=$line -split '\s+'
                if ($parts.Count -le [Math]::Max($methodIndex,$statusIndex) -or $parts[$methodIndex] -ne 'GET' -or $parts[$statusIndex] -notmatch '^[1-5]\d{2}$') {continue}
            } elseif ($line -notmatch '(?i)\bGET\s+.*HTTP/\d|\bGET\s+\S+.*\b[1-5]\d{2}\b|\bstatus(?:Code|_code)?["\x27]?\s*[:=]') {continue}
            foreach ($m in [regex]::Matches($line,'(?i)probe_id=([a-f0-9]{32})(?![a-f0-9])')) {
                $id=$m.Groups[1].Value.ToLowerInvariant()
                if ($probeOwners.ContainsKey($id)) {if (-not $hits.ContainsKey($id)) {$hits[$id]=@{}};$hits[$id][$lf.Tech]=$true}
            }
        }
    }
    if ($dockerCmd -and -not $NoDocker) {
        foreach ($c in $containers) {
            try {
                $raw=& $dockerCmd.Source logs --since $epoch --tail $Lines $c.ID 2>&1
                foreach ($line in @($raw)) {
                    $str=[string]$line
                    # Exigir indicio HTTP para evitar correlacionar un simple mensaje de error/debug.
                    if ($str -notmatch '(?i)HTTP/\d|\bstatus(?:Code|_code)?\s*[:=]|\bGET\s+\S+\s+[1-5]\d{2}') {continue}
                    foreach ($m in [regex]::Matches($str,'(?i)probe_id=([a-f0-9]{32})(?![a-f0-9])')) {
                        $id=$m.Groups[1].Value.ToLowerInvariant()
                        if ($probeOwners.ContainsKey($id)) {if (-not $hits.ContainsKey($id)) {$hits[$id]=@{}};$hits[$id]['Docker: '+$c.Name]=$true}
                    }
                }
            } catch {}
        }
    }
}
$rows=New-Object System.Collections.ArrayList
foreach ($r in $results) {
    $d=$r.Domain;$details=$domains[$d];$confirmed=$false;$local=$false
    foreach ($token in $hits.Keys) {
        if ($probeOwners[$token].Domain -ne $d) {continue}
        if ($probeOwners[$token].Kind -eq 'Public') {$confirmed=$true} else {$local=$true}
        foreach ($source in $hits[$token].Keys) {
            if ($source -like 'Docker: *') {$details.Tech['Docker']=$true;$details.Backends[$source]=$true}
            else {$details.Tech[$source]=$true}
        }
    }
    $valid='No confirmado'
    if ($r.Skip) {$valid='Por validar'} elseif ($confirmed) {$valid='Confirmado'} elseif ($local) {$valid='Confirmado localmente'}
    $tech=@($details.Tech.Keys | Sort-Object) -join ' + '
    $back=@($details.Backends.Keys | Sort-Object) -join '; ';if (-not $back) {$back='Por identificar'}
    [void]$rows.Add([pscustomobject][ordered]@{Dominio=$d;'HTTP/HTTPS'=$r.Codes;'Destino DNS'=$r.DNS;'Tecnología'=$tech;'Backend / Contenedor'=$back;'Validación EC2'=$valid})
}
foreach ($o in $orphans) {[void]$rows.Add($o)}
if ($rows.Count) {$csv=@($rows | ConvertTo-Csv -NoTypeInformation)}
else {$csv=@('"Dominio","HTTP/HTTPS","Destino DNS","Tecnología","Backend / Contenedor","Validación EC2"')}
if ($OutputFile) {
    [IO.File]::WriteAllLines([IO.Path]::GetFullPath($OutputFile),[string[]]$csv,[Text.UTF8Encoding]::new($true))
}
$csv
