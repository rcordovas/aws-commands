#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Inventario de dominios web, backends Nginx/Docker y correlación local.
Python 3.6+. GET /?probe_id=UUID, sin credenciales ni redirecciones.
CSV consolidado de seis columnas: dominios y servicios web sin dominio asociado.
Destino DNS incluye el FQDN del ELB detectado por DNS o Route 53 (--route53).
No modifica configuración ni registros.
"""
import argparse
import csv
import glob
import gzip
import html
import http.client
import ipaddress
import json
import os
import re
import shutil
import socket
import ssl
import stat
import subprocess
import sys
import time
import uuid
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import urlsplit

DOMAIN = re.compile(r"^(?:\*\.)?(?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z](?:[a-z0-9-]{0,61}[a-z0-9])?$", re.I)
HTTP = re.compile(r'\b(?:GET|HEAD|POST|PUT|PATCH|DELETE|OPTIONS|CONNECT|TRACE)\s+\S+\s+HTTP/\d', re.I)
HOST_FIELD = re.compile(r'(?i)(?:^|[,;\s])(?:host|http_host|request_host|vhost|server_name)\s*[:=]\s*["\']?([^"\'\s,;<>]+)')
HOST_KEYS = {"host", "http_host", "request_host", "vhost", "server_name",
             "http.host", "url.domain", "server.address", "http.request.header.host"}
APP_KEYS = {"VIRTUAL_HOST", "APP_DOMAIN", "PUBLIC_DOMAIN", "SITE_DOMAIN", "SERVER_NAME",
            "PUBLIC_HOST", "APP_HOST", "APP_URL", "SITE_URL", "PUBLIC_URL",
            "NEXTAUTH_URL", "AUTH_URL", "NUXT_PUBLIC_SITE_URL", "DJANGO_ALLOWED_HOSTS",
            "ALLOWED_HOSTS", "SERVER_DOMAIN", "DOMAIN_NAME"}
ENV_RE = re.compile(r'^\s*(?:export\s+)?([A-Z][A-Z0-9_]*)\s*[:=]\s*(.*?)\s*[,;]?\s*$', re.M)
PROBE_RE = re.compile(r'(?i)probe_id=([a-f0-9]{32})(?![a-f0-9])')
PROBE_AGENT = "Inventario-Dominios-Resumen/1.2"
ACCESS_STATUS = re.compile(r'(?i)(?:HTTP/\d(?:\.\d+)?["\']?\s+[1-5]\d{2}\b|["\']?(?:status(?:_code)?|statusCode|DownstreamStatus|OriginStatus)["\']?\s*[:=]\s*["\']?[1-5]\d{2}\b|\bGET\s+\S+\s+[1-5]\d{2}\b)')
COMMON_HTTP = {80,81,3000,3010,3020,4000,5000,5001,5173,5601,7000,8000,8008,
               8080,8081,8082,8088,8090,8765,8770,8888,9000,9090}
COMMON_HTTPS = {443,4443,8443,9443,10443}
# Puertos de protocolos no HTTP habituales. El puerto interno Docker prevalece.
NON_WEB = {21,22,23,25,53,110,143,389,445,465,587,636,993,995,1433,1521,2049,
           2181,2379,2380,3306,33060,4369,5432,5671,5672,6379,6380,9042,9092,
           11211,1521,27017,27018,27019,28017,50000}
DB_IMAGE = re.compile(r'(?i)(?:^|[/_.:-])(?:mongo(?:db)?|postgres(?:ql)?|mysql|mariadb|redis|valkey|memcached|cassandra|mssql|oracle-db|rabbitmq|kafka)(?:$|[/_.:-])')


def nginx_tree(text):
    # Árbol ligero de bloques y directivas; no ejecuta ni reescribe Nginx.
    tokens = re.findall(r'''(?:"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\$\{[^}]*\}|[{};]|[^\s{};]+)''', text)
    root, stack, pending = [], [], []
    stack.append(root)
    for token in tokens:
        if token == "{":
            if pending:
                children = []
                stack[-1].append((pending, children))
                stack.append(children)
            pending = []
        elif token == "}":
            if len(stack) > 1:
                stack.pop()
            pending = []
        elif token == ";":
            if pending:
                stack[-1].append((pending, None))
            pending = []
        else:
            pending.append(token.strip("\"'"))
    return root


def nginx_nodes(tree):
    for head, children in tree:
        yield head, children
        if children is not None:
            yield from nginx_nodes(children)


def endpoint_parts(value, scheme="HTTP"):
    """Devuelve host, puerto y protocolo; no incluye credenciales ni rutas."""
    if "$" in value or value.startswith("unix:") or "://" in value and not value.startswith(("http://", "https://")):
        return None
    try:
        url = urlsplit(value if "://" in value else scheme.lower() + "://" + value)
        if not url.hostname or url.username or url.password:
            return None
        return (url.hostname.lower().rstrip("."), url.port or (443 if url.scheme == "https" else 80), url.scheme.upper())
    except (ValueError, TypeError):
        return None


def normalize(value):
    """Conserva nombres DNS concretos y comodines explícitos; descarta IPs."""
    if not isinstance(value, str):
        return None
    value = value.strip().strip('"`\'').lower()
    if not value or any(x in value for x in ("$", "{", "}", "\\", "%", "@")):
        return None
    if value.startswith(("http://", "https://")):
        try:
            value = urlsplit(value).hostname or ""
        except ValueError:
            return None
    elif re.search(r":\d+$", value):
        value = value.rsplit(":", 1)[0]
    value = value.rstrip(".")
    # Nginx .example.com cubre la raíz y subdominios; se conserva el patrón.
    if value.startswith("."):
        value = "*" + value
    try:
        ipaddress.ip_address(value.strip("[]"))
        return None
    except ValueError:
        pass
    star = value.startswith("*.")
    try:
        value = ("*." if star else "") + (value[2:] if star else value).encode("idna").decode("ascii")
    except UnicodeError:
        return None
    if len(value) > 253 or not DOMAIN.fullmatch(value):
        return None
    if value == "localhost.localdomain" or value.endswith((".localhost", ".localdomain")):
        return None
    return value


def values(value):
    return re.split(r'[,\s]+', value.strip().strip('"`\'').strip("[]"))


def config_env(text):
    for key, value in ENV_RE.findall(text):
        if key in APP_KEYS:
            value = re.split(r'\s+#', value, maxsplit=1)[0]
            yield from values(value)


def traefik_hosts(text):
    # HostRegexp no demuestra un nombre DNS concreto.
    for group in re.findall(r'\b(?:Host|HostSNI)\s*\(([^)]*)\)', text, re.I):
        yield from re.findall(r'[`"\']([^"`\']+)[`"\']', group)


def run(args, timeout=12, include_stderr=False):
    try:
        result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT if include_stderr else subprocess.DEVNULL,
                                timeout=timeout, check=False)
        # Python 3.6 no admite subprocess.run(text=True).
        return result.stdout.decode("utf-8", "replace") if result.returncode == 0 else ""
    except (OSError, subprocess.TimeoutExpired):
        return ""


def safe_address(address):
    """Permite destinos privados de la VPC y locales; excluye metadatos/link-local."""
    ip = ipaddress.ip_address(address.split("%")[0])
    if isinstance(ip, ipaddress.IPv6Address) and ip.ipv4_mapped:
        ip = ip.ipv4_mapped
    if ip.is_loopback:
        return True
    return not (
        ip.is_link_local or ip.is_unspecified or ip.is_multicast
        or ip.is_reserved
        or str(ip) in {"fd00:ec2::254", "100.100.100.200", "192.0.0.192"}
    )


def resolve_domain(domain):
    addresses = socket.getaddrinfo(domain, 0, type=socket.SOCK_STREAM)
    # No repetir la resolución DNS durante la conexión. Evita cambios de destino.
    return list(dict.fromkeys(
        (family, socktype, proto, address)
        for family, socktype, proto, _, address in addresses
        if safe_address(address[0])
    ))


def connect_address(addresses, port, timeout):
    """Conecta a una dirección DNS ya validada, con límite compartido de conexión."""
    deadline = time.monotonic() + timeout
    last = OSError("No hay direcciones disponibles")
    for family, socktype, proto, address in addresses:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise socket.timeout("Tiempo de conexión agotado")
        sock = socket.socket(family, socktype, proto)
        try:
            sock.settimeout(remaining)
            sock.connect((address[0], port, *address[2:]))
            sock.settimeout(timeout)
            return sock
        except OSError as exc:
            last = exc
            sock.close()
    raise last


class PinnedHTTPConnection(http.client.HTTPConnection):
    def __init__(self, domain, port, addresses, timeout):
        super().__init__(domain, port=port, timeout=timeout)
        self.addresses = addresses

    def connect(self):
        self.sock = connect_address(self.addresses, self.port, self.timeout)


class PinnedHTTPSConnection(http.client.HTTPSConnection):
    def __init__(self, domain, port, addresses, timeout, context):
        super().__init__(domain, port=port, timeout=timeout, context=context)
        self.addresses = addresses
        self.tls_context = context

    def connect(self):
        raw = connect_address(self.addresses, self.port, self.timeout)
        try:
            # Mantiene el nombre DNS original para SNI y validación del certificado.
            self.sock = self.tls_context.wrap_socket(raw, server_hostname=self.host)
        except Exception:
            raw.close()
            raise


def request_code(domain, port, addresses, timeout, tls_context=None, probe_id=None):
    conn = None
    try:
        if tls_context is None:
            conn = PinnedHTTPConnection(domain, port, addresses, timeout)
        else:
            conn = PinnedHTTPSConnection(domain, port, addresses, timeout, tls_context)
        # GET / con identificador sintético; sin cookies, autenticación ni cuerpo.
        # No sigue Location: el 301/302 original se registra como tal.
        path = "/?probe_id=" + probe_id if probe_id else "/"
        agent = PROBE_AGENT + (" probe_id=" + probe_id if probe_id else "")
        conn.request("GET", path, headers={
            "Host": domain,
            "User-Agent": agent,
            "Accept": "*/*",
            "Cache-Control": "no-cache",
            "Connection": "close",
        })
        response = conn.getresponse()
        # No lee, guarda ni muestra el cuerpo de la respuesta.
        code = str(response.status)
        response.close()
        return code
    except ssl.CertificateError:
        return "CERTIFICADO_TLS_INVALIDO"
    except ssl.SSLError as exc:
        # SSLCertVerificationError apareció en Python 3.7.
        # En Python 3.6 OpenSSL puede reportar la verificación como SSLError.
        verification_error = getattr(ssl, "SSLCertVerificationError", None)
        if ((verification_error is not None and isinstance(exc, verification_error))
                or getattr(exc, "reason", "") == "CERTIFICATE_VERIFY_FAILED"
                or "CERTIFICATE_VERIFY_FAILED" in str(exc).upper()
                or "CERTIFICATE VERIFY FAILED" in str(exc).upper()):
            return "CERTIFICADO_TLS_INVALIDO"
        return "ERROR_TLS"
    except (socket.timeout, TimeoutError):
        return "TIMEOUT"
    except ConnectionRefusedError:
        return "CONEXION_RECHAZADA"
    except (http.client.HTTPException, OSError, ValueError):
        return "SIN_RESPUESTA_HTTP"
    finally:
        if conn is not None:
            conn.close()


def ip_text(value):
    try:
        addr = ipaddress.ip_address(str(value).split("%")[0])
        return str(addr.ipv4_mapped or addr) if isinstance(addr, ipaddress.IPv6Address) else str(addr)
    except ValueError:
        return None


def local_interfaces():
    result = {"127.0.0.1", "::1"}
    try:
        for interface in json.loads(run(["ip", "-j", "address", "show"], timeout=3) or "[]"):
            for item in interface.get("addr_info", []):
                address = ip_text(item.get("local"))
                if address and safe_address(address):
                    result.add(address)
    except (ValueError, TypeError):
        pass
    if len(result) == 2:
        for word in run(["hostname", "-I"], timeout=3).split():
            address = ip_text(word)
            if address and safe_address(address):
                result.add(address)
    return result


def imds_addresses():
    """IMDSv2: solo direcciones de red propias, nunca credenciales ni roles."""
    result = set()
    conn = None
    try:
        conn = http.client.HTTPConnection("169.254.169.254", timeout=1)
        conn.request("PUT", "/latest/api/token",
                     headers={"X-aws-ec2-metadata-token-ttl-seconds": "60"})
        response = conn.getresponse()
        if response.status != 200:
            return result
        token = response.read(4096).decode("ascii")
        conn.close()
        conn = None

        def get(path):
            c = http.client.HTTPConnection("169.254.169.254", timeout=1)
            try:
                c.request("GET", "/latest/meta-data/" + path,
                          headers={"X-aws-ec2-metadata-token": token})
                r = c.getresponse()
                return r.read(8192).decode("ascii", "replace") if r.status == 200 else ""
            except (OSError, http.client.HTTPException):
                return ""
            finally:
                c.close()
        for field in ("public-ipv4", "local-ipv4"):
            for word in get(field).split():
                address = ip_text(word)
                if address:
                    result.add(address)
        for mac in get("network/interfaces/macs/").split()[:16]:
            if not re.fullmatch(r"[0-9a-fA-F:]{17}/?", mac):
                continue
            for field in ("public-ipv4s", "local-ipv4s", "ipv6s"):
                for word in get("network/interfaces/macs/" + mac.rstrip("/") + "/" + field).split():
                    address = ip_text(word)
                    if address:
                        result.add(address)
    except (OSError, http.client.HTTPException, UnicodeError, ValueError):
        pass
    finally:
        if conn is not None:
            conn.close()
    return result


def numeric_addresses(addresses):
    out = []
    for address in addresses:
        try:
            out.extend((family, kind, proto, sockaddr)
                       for family, kind, proto, _, sockaddr in
                       socket.getaddrinfo(address, 0, type=socket.SOCK_STREAM,
                                          flags=socket.AI_NUMERICHOST))
        except (OSError, ValueError):
            pass
    return list(dict.fromkeys(out))


def is_elb_dns(name):
    """DNS de ELB clásico y v2: región antes o después de la etiqueta elb."""
    name = normalize(name)
    return bool(name and (
        name.endswith((".elb.amazonaws.com", ".elb.amazonaws.com.cn"))
        or re.search(r"\.elb\.[a-z0-9-]+\.amazonaws\.com(?:\.cn)?$", name)))


def dns_details(domain, instance_ips, route53, use_dig=True):
    """Resuelve el destino real del cliente y, si hay dig, consulta A/AAAA/CNAME."""
    try:
        addresses = resolve_domain(domain)
    except (OSError, ValueError):
        addresses = []
    resolver_ips = {ip_text(item[3][0]) for item in addresses}
    resolver_ips.discard(None)
    dns_ips, aliases = set(), set()
    if use_dig and shutil.which("dig"):
        for record_type in ("A", "AAAA", "CNAME"):
            raw = run(["dig", "+short", "+time=2", "+tries=1", domain, record_type], timeout=4)
            for value in raw.splitlines():
                v = value.strip()
                ip = ip_text(v)
                if ip:
                    dns_ips.add(ip)
                elif normalize(v):
                    aliases.add(v.rstrip(".").lower())
        # DNS puede diferir de /etc/hosts; no confundir las dos evidencias.
        ips = dns_ips or resolver_ips
    else:
        ips = resolver_ips
        # Alternativa sin dig: algunos resolvers devuelven el nombre canónico.
        # No deducir el balanceador únicamente a partir de una IP.
        if addresses:
            try:
                for _, _, _, canonical, _ in socket.getaddrinfo(
                        domain, 0, type=socket.SOCK_STREAM, flags=socket.AI_CANONNAME):
                    name = normalize(canonical)
                    if name and name != domain:
                        aliases.add(name)
            except (OSError, ValueError):
                pass
    route_aliases = set(filter(None, map(normalize, route53.get(domain, set()))))
    # Preferir el destino visible en el DNS/resolver de esta instancia.
    # Los Alias de Route 53 pueden representar varios destinos configurados.
    dns_elbs = sorted(a for a in aliases if is_elb_dns(a))
    route_elbs = sorted(a for a in route_aliases if is_elb_dns(a))
    target = ""
    if dns_elbs:
        target = "ELB (CNAME/Alias): " + " | ".join(dns_elbs)
    elif any(a.endswith(".cloudfront.net") for a in aliases):
        target = "CloudFront (CNAME/Alias)"
    elif route_elbs:
        target = "ELB (CNAME/Alias): " + " | ".join(route_elbs) + " (Route53)"
    elif any(a.endswith(".cloudfront.net") for a in route_aliases):
        target = "CloudFront (CNAME/Alias)"
    elif aliases or route_aliases:
        target = "CNAME/Alias: " + " | ".join(sorted(aliases | route_aliases))
    if not ips:
        result = "SIN_A_AAAA/ERROR_DNS"
    elif not instance_ips:
        result = "SIN_IP_INSTANCIA_PARA_COMPARAR"
    elif ips <= instance_ips:
        result = "Sí (IP coincide)"
    elif ips & instance_ips:
        result = "Parcial (alguna IP coincide)"
    else:
        result = "No coincide"
    if ips:
        result += " [" + ", ".join(sorted(ips)) + "]"
    if target:
        result += "; " + target
    if dns_ips and dns_ips != resolver_ips:
        result += "; resolver usado por GET: " + (", ".join(sorted(resolver_ips)) or "sin resolución")
    return addresses, result


def route53_aliases(domains):
    """Lectura opcional de Alias/CNAME, incluyendo cadenas entre zonas accesibles."""
    result = defaultdict(set)
    if not domains:
        return result
    if not shutil.which("aws"):
        print("Aviso: --route53 requiere AWS CLI; se continúa con DNS.", file=sys.stderr)
        return result

    def aws_json(command):
        try:
            raw = run(["aws", "--no-cli-pager", "--cli-connect-timeout", "5",
                       "--cli-read-timeout", "10", *command, "--output", "json"], timeout=25)
            if not raw:
                print("Aviso: consulta Route 53 no disponible (" + command[1]
                      + "); revisar permisos/credenciales. Se continúa con DNS.", file=sys.stderr)
                return {}
            data = json.loads(raw)
            return data if isinstance(data, dict) else {}
        except (ValueError, TypeError):
            return {}

    zones = aws_json(["route53", "list-hosted-zones"]).get("HostedZones", []) or []
    zone_cache = {}

    def zone_records(zone):
        zid = zone["Id"]
        if zid not in zone_cache:
            mapping = defaultdict(set)
            records = aws_json(["route53", "list-resource-record-sets",
                                "--hosted-zone-id", zid]).get("ResourceRecordSets", []) or []
            for record in records:
                if record.get("Type") not in ("A", "AAAA", "CNAME"):
                    continue
                name = normalize(record.get("Name"))
                if not name:
                    continue
                alias = record.get("AliasTarget") or {}
                if alias.get("DNSName"):
                    target = normalize(alias["DNSName"])
                    if target:
                        mapping[name].add(target)
                elif record.get("Type") == "CNAME":
                    for value in record.get("ResourceRecords", []):
                        target = normalize(value.get("Value"))
                        if target:
                            mapping[name].add(target)
            zone_cache[zid] = mapping
        return zone_cache[zid]

    for domain in domains:
        seen, pending = {domain}, [(domain, 0)]
        while pending:
            name, depth = pending.pop()
            if depth >= 8:
                continue
            # Los registros pueden existir en zonas públicas y privadas.
            for zone in zones:
                zone_name = str(zone.get("Name", "")).rstrip(".").lower()
                if not zone_name or not zone.get("Id") or not (
                        name == zone_name or name.endswith("." + zone_name)):
                    continue
                for target in zone_records(zone).get(name, set()):
                    if target == domain:
                        continue
                    result[domain].add(target)
                    if target not in seen and not is_elb_dns(target) and not target.endswith(".cloudfront.net"):
                        seen.add(target)
                        pending.append((target, depth + 1))
    return result


class Inventory:
    def __init__(self, args):
        self.a = args
        self.root = Path(args.root)
        self.results = defaultdict(set)
        self.config_seen = set()
        self.log_paths = defaultdict(list)
        self.formats = defaultdict(dict)
        self.log_seen = set()
        self.app_dirs = set()
        self.tomcat_patterns = defaultdict(dict)
        self.probe_paths = {}
        self.probe_dirs = set()
        self.probe_containers = {}
        self.docker_bindings = []
        self.docker_nodes = defaultdict(set)
        self.docker_ips = defaultdict(set)
        self.docker_domains = defaultdict(set)
        self.docker_labels = {}
        self.nginx_routes = defaultdict(set)
        self.nginx_listeners = defaultdict(set)
        self.nginx_upstreams = defaultdict(set)
        self.service_rows = []
        self.services = {}
        self.web_ports = {"HTTP": {80}, "HTTPS": {443}}
        self.limit_bytes = args.max_mb * 1024 * 1024

    def path(self, path):
        return self.root / str(path).lstrip("/")

    def add(self, candidate, tech, origin):
        domain = normalize(candidate)
        if domain:
            self.results[domain].add(f"{tech} ({origin})")

    def read(self, path):
        try:
            if path.is_file():
                with path.open("rb") as f:
                    return f.read(min(self.limit_bytes, 2 * 1024 * 1024)).decode("utf-8", "replace")
        except (OSError, ValueError):
            pass
        return ""

    def paths(self, patterns):
        for pattern in patterns:
            for p in sorted(glob.glob(str(self.path(pattern)), recursive=False)):
                file = Path(p)
                if file.is_file():
                    yield file

    def walk(self, path, depth=3, limit=3000):
        if not path.is_dir():
            return
        skip = {"node_modules", ".git", ".svn", ".venv", "venv", "vendor", "cache",
                ".cache", "dist", "build", ".next", "coverage", "sites-available"}
        seen = 0
        try:
            for base, dirs, files in os.walk(path, followlinks=False):
                level = len(Path(base).relative_to(path).parts)
                dirs[:] = sorted(d for d in dirs if d not in skip and not d.startswith(".") and level < depth)
                for name in sorted(files):
                    seen += 1
                    if seen > limit:
                        return
                    yield Path(base) / name
        except OSError:
            return

    def include(self, value, parent, tech):
        # Las rutas internas de un contenedor no son rutas del host.
        # Su configuración se descubre mediante los montajes inspeccionados.
        if tech.startswith("Docker/"):
            return
        value = value.strip().strip('"`\'')
        if not value or "$" in value or "|" in value or value.startswith(("http:", "https:")):
            return
        if value.startswith("/"):
            pattern = str(self.path(value))
        else:
            prefix = self.path("/etc/nginx" if tech.endswith("Nginx") else "/etc/apache2")
            if tech.endswith("Apache") and str(parent).startswith(str(self.path("/etc/httpd"))):
                prefix = self.path("/etc/httpd")
            pattern = str(prefix / value)
            if not glob.glob(pattern):
                pattern = str(parent / value)
        for name in sorted(glob.glob(pattern))[:200]:
            p = Path(name)
            if p.is_file():
                self.config(p, tech)
            elif p.is_dir():
                for item in self.walk(p, 1, 200):
                    self.config(item, tech)

    def config(self, path, tech):
        try:
            key = (str(path.resolve()), tech)
        except OSError:
            return
        if key in self.config_seen or len(self.config_seen) >= 4000:
            return
        self.config_seen.add(key)
        text = self.read(path)
        if not text:
            return
        self.parse_config(text, tech, path.parent)

    def parse_config(self, text, tech, parent):
        source = "configuración"
        # Los comentarios no se interpretan como configuración.
        clean = re.sub(r'(?m)^\s*#.*$', '', text)
        if tech.endswith("Nginx"):
            clean = re.sub(r'(?m)\s+#.*$', '', clean)
            # Solo Nginx del host: los upstream de un contenedor tienen su
            # propio espacio de red y no deben confundirse con los del host.
            if not tech.startswith("Docker/"):
                self.parse_nginx_routes(clean)
            for endpoint, opts in re.findall(r'\blisten\s+([^\s;]+)([^;]*);', clean):
                port = endpoint.rsplit(":", 1)[-1]
                if port.isdigit() and 1 <= int(port) <= 65535 and "quic" not in opts:
                    self.web_ports["HTTPS" if "ssl" in opts.split() or port == "443" else "HTTP"].add(int(port))
            for group in re.findall(r'\bserver_name\s+([^;{}]+);', clean):
                for name in values(group):
                    if not name.startswith("~"):
                        self.add(name, tech, source)
            for name, body in re.findall(r'\blog_format\s+(\S+)\s+(?:escape=\S+\s+)?([^;]+);', clean, re.S):
                parts = re.findall(r"'([^']*)'|\"([^\"]*)\"", body)
                fmt = "".join(x or y for x, y in parts)
                self.formats[tech][name] = ("nginx", fmt)
            for file, fmt in re.findall(r'\baccess_log\s+(\S+)(?:\s+(\S+))?[^;]*;', clean):
                if not tech.startswith("Docker/") and file.startswith("/") and "$" not in file:
                    self.log_paths[tech].append((self.path(file.strip('"`\'')), fmt or "combined"))
            for file in re.findall(r'\binclude\s+([^;]+);', clean):
                self.include(file, parent, tech)
        elif tech.endswith("Apache"):
            for endpoint, opts in re.findall(r'(?im)^\s*Listen\s+(\S+)([^\r\n#]*)', clean):
                port = endpoint.rsplit(":", 1)[-1]
                if port.isdigit() and 1 <= int(port) <= 65535:
                    self.web_ports["HTTPS" if "https" in opts.lower() or port in ("443", "8443") else "HTTP"].add(int(port))
            for group in re.findall(r'(?im)^\s*Server(?:Name|Alias)\s+([^\r\n#]+)', clean):
                for name in values(group):
                    self.add(name, tech, source)
            for fmt, nickname in re.findall(r'(?im)^\s*LogFormat\s+"((?:\\.|[^"])*)"\s+(\S+)', clean):
                self.formats[tech][nickname] = ("apache", fmt.replace(r'\"', '"'))
            for file, fmt in re.findall(r'(?im)^\s*CustomLog\s+["\']?([^"\'\s]+)["\']?\s+(\S+)', clean):
                if tech.startswith("Docker/"):
                    continue
                file = file.replace("${APACHE_LOG_DIR}", "/var/log/apache2")
                if file.startswith("/") and "$" not in file:
                    self.log_paths[tech].append((self.path(file), fmt))
                elif file.startswith("logs/"):
                    self.log_paths[tech].append((self.path("/var/log/httpd") / Path(file).name, fmt))
            for file in re.findall(r'(?im)^\s*Include(?:Optional)?\s+([^\r\n#]+)', clean):
                self.include(file, parent, tech)
        elif tech.endswith("Tomcat"):
            clean = re.sub(r'<!--.*?-->', '', clean, flags=re.S)
            for connector in re.findall(r'<Connector\b([^>]+)>', clean, re.S | re.I):
                attrs = {k.lower(): v for k, v in re.findall(r'([\w]+)\s*=\s*"([^"]*)"', connector)}
                port = attrs.get("port", "")
                if "ajp" not in attrs.get("protocol", "").lower() and port.isdigit() and 1 <= int(port) <= 65535:
                    tls = attrs.get("sslenabled", "").lower() == "true" or attrs.get("scheme", "").lower() == "https"
                    self.web_ports["HTTPS" if tls else "HTTP"].add(int(port))
            for host in re.findall(r'<Host\b([^>]+)>', clean, re.I):
                for name in re.findall(r'\bname\s*=\s*["\']([^"\']+)["\']', host, re.I):
                    self.add(name, tech, source)
            for name in re.findall(r'<Alias>\s*([^<]+)\s*</Alias>', clean, re.I):
                self.add(name, tech, source)
            # AccessLogValve: el patrón puede incluir Host real o nombre del vhost.
            for valve in re.findall(r'<Valve\b([^>]+)>', clean, re.S | re.I):
                attrs = {k.lower(): html.unescape(v) for k, v in re.findall(r'([\w]+)\s*=\s*"([^"]*)"', valve)}
                if "accesslogvalve" not in attrs.get("classname", "").lower():
                    continue
                fmt = attrs.get("pattern", "")
                prefix = attrs.get("prefix", "access_log")
                if fmt:
                    if self.log_regex("apache", fmt):
                        self.tomcat_patterns[tech][prefix] = ("apache", fmt)
                    directory = attrs.get("directory", "logs")
                    if tech.startswith("Docker/"):
                        continue
                    logdir = self.path(directory) if directory.startswith("/") else parent.parent / directory
                    for file in logdir.glob(prefix + "*"):
                        self.log_paths[tech].append((file, "__tomcat_access__"))
        elif tech.endswith("HAProxy"):
            for group in re.findall(r'(?im)^\s*acl\s+\S+\s+(?:hdr\(host\)|req\.hdr\(host\)|hdr_dom\(host\))\s+([^\r\n#]+)', clean):
                for name in values(group):
                    self.add(name, tech, source)
        elif tech.endswith("Traefik"):
            for name in traefik_hosts(clean):
                self.add(name, tech, source)
        elif tech.endswith("Caddy"):
            for name in re.findall(r'(?m)^\s*([^\s{}#]+(?:\s*,\s*[^\s{}#]+)*)\s*\{', clean):
                for item in values(name):
                    self.add(item, tech, source)
        elif tech.endswith("Node.js"):
            for name in config_env(clean):
                self.add(name, tech, source)

    def parse_nginx_routes(self, text):
        for head, children in nginx_nodes(nginx_tree(text)):
            if children is None:
                continue
            if len(head) >= 2 and head[0] == "upstream":
                for directive, child in children:
                    if child is None and len(directive) >= 2 and directive[0] == "server":
                        if "down" not in directive[2:]:
                            self.nginx_upstreams[head[1].lower()].add(directive[1])
            if head != ["server"]:
                continue
            names = set()
            for directive, child in children:
                if child is None and directive[0] == "server_name":
                    names.update(filter(None, map(normalize, directive[1:])))
            for domain in names:
                for directive, child in children:
                    if child is None and len(directive) >= 2 and directive[0] == "listen":
                        port = directive[1].rsplit(":", 1)[-1]
                        if port.isdigit() and 1 <= int(port) <= 65535:
                            self.nginx_listeners[domain].add(("HTTPS" if "ssl" in directive or port == "443" else "HTTP", int(port)))
                for directive, child in nginx_nodes(children):
                    if child is None and len(directive) >= 2 and directive[0] == "proxy_pass":
                        ep = endpoint_parts(directive[1])
                        self.nginx_routes[domain].add(ep if ep else ("DINAMICO/UNIX",0,"HTTP"))

    def discover_config(self):
        shops = {
            "Nginx": ["/etc/nginx/nginx.conf", "/etc/nginx/conf.d/*.conf",
                      "/etc/nginx/sites-enabled/*", "/usr/local/nginx/conf/nginx.conf"],
            "Apache": ["/etc/apache2/apache2.conf", "/etc/apache2/sites-enabled/*",
                       "/etc/apache2/conf-enabled/*", "/etc/httpd/conf/httpd.conf",
                       "/etc/httpd/conf.d/*.conf", "/usr/local/apache2/conf/httpd.conf",
                       "/opt/bitnami/apache/conf/httpd.conf", "/opt/bitnami/apache/conf/vhosts/*.conf"],
            "Tomcat": ["/etc/tomcat*/server.xml", "/opt/tomcat*/conf/server.xml",
                       "/usr/local/tomcat*/conf/server.xml", "/var/lib/tomcat*/conf/server.xml"],
            "HAProxy": ["/etc/haproxy/haproxy.cfg", "/etc/haproxy/conf.d/*.cfg"],
            "Traefik": ["/etc/traefik/*.yml", "/etc/traefik/*.yaml", "/etc/traefik/*.toml",
                        "/etc/traefik/dynamic/*.yml", "/etc/traefik/dynamic/*.yaml", "/etc/traefik/dynamic/*.toml"],
            "Caddy": ["/etc/caddy/Caddyfile", "/etc/caddy/conf.d/*"],
        }
        for tech, patterns in shops.items():
            for file in self.paths(patterns):
                self.config(file, tech)

    def process_node(self):
        if self.root != Path("/"):
            return
        for proc in Path("/proc").glob("[0-9]*"):
            try:
                name = (proc / "comm").read_text().strip()
                if name not in {"node", "nodejs", "npm", "PM2", "next-server"} and not name.startswith(("PM2 ", "next-server", "node ")):
                    continue
                for entry in (proc / "environ").read_bytes().decode("utf-8", "replace").split("\0"):
                    key, sep, value = entry.partition("=")
                    if sep and key in APP_KEYS:
                        for host in values(value):
                            self.add(host, "Node.js", "configuración")
                cwd = (proc / "cwd").resolve(strict=True)
                if cwd not in {Path("/"), Path("/root"), Path("/home"), Path("/tmp")}:
                    self.app_dirs.add(cwd)
            except (OSError, ValueError):
                continue

    def node_config(self):
        self.process_node()
        roots = [self.path(x) for x in ("/var/www", "/srv", "/opt", "/home", "/usr/share/nginx/html")]
        roots += [self.path(x) for x in self.a.app_dir]
        for root in roots:
            for file in self.walk(root, 4, 12000):
                if file.name == "package.json":
                    self.app_dirs.add(file.parent)
        for folder in sorted(self.app_dirs, key=str)[:500]:
            for name in (".env", ".env.local", ".env.production", ".env.production.local",
                         "ecosystem.config.js", "ecosystem.config.cjs", "ecosystem.config.json",
                         "config.js", "config.json"):
                file = folder / name
                if not file.is_file():
                    continue
                self.config(file, "Node.js")
                if file.suffix == ".json":
                    try:
                        obj = json.loads(self.read(file))
                        self.node_json(obj)
                    except (ValueError, TypeError):
                        pass
            for p in self.walk(folder / "logs", 1, 100):
                if re.search(r'(?i)(access|request|error|\.log(?:\.|$))', p.name):
                    self.log_paths["Node.js"].append((p, None))

    def node_json(self, obj):
        if isinstance(obj, dict):
            for k, v in obj.items():
                if k in APP_KEYS and isinstance(v, str):
                    for name in values(v):
                        self.add(name, "Node.js", "configuración")
                elif isinstance(v, (list, dict)):
                    self.node_json(v)
        elif isinstance(obj, list):
            for value in obj:
                self.node_json(value)

    def log_regex(self, dialect, fmt):
        if not fmt:
            return None
        token = re.compile(r'\$\{?([a-zA-Z_][\w]*)\}?') if dialect == "nginx" else re.compile(r'%(?:[!\d,<>]+)?(?:\{([^}]+)\})?([A-Za-z%])')
        chunks = []
        last = 0
        groups = 0
        for m in token.finditer(fmt):
            chunks.append(re.escape(fmt[last:m.start()]))
            if dialect == "nginx":
                is_host = m.group(1) in {"host", "http_host", "server_name"}
            else:
                is_host = m.group(2) in ("v", "V") or (m.group(2) == "i" and (m.group(1) or "").lower() == "host")
            if is_host:
                groups += 1
                chunks.append(r'(?P<h%d>[^\s",;]+)' % groups)
            else:
                chunks.append(".*?")
            last = m.end()
        chunks.append(re.escape(fmt[last:]))
        if not groups:
            return None
        try:
            return re.compile("^" + "".join(chunks) + "$")
        except re.error:
            return None

    def json_log(self, obj, tech, is_access=False, depth=0):
        if not isinstance(obj, dict):
            return
        if isinstance(obj.get("log"), str) and depth < 2:
            self.log_line(obj["log"], tech, is_access, [], depth=depth+1)
        # No se toma el campo host de un log de sistema genérico.
        request_evidence = is_access or any(k in obj for k in
            ("request", "req", "http", "method", "request_method", "status", "status_code", "httpRequest", "requestHost", "RequestHost", "RequestMethod", "DownstreamStatus"))
        if request_evidence:
            for k, value in obj.items():
                if k.lower() in HOST_KEYS or k in ("RequestHost", "requestHost"):
                    if isinstance(value, str):
                        self.add(value, tech, "log")
            for key in ("request", "req", "httpRequest"):
                req = obj.get(key)
                if isinstance(req, dict):
                    for k in ("host", "hostname", "authority"):
                        self.add(req.get(k), tech, "log")
                    headers = req.get("headers")
                    if isinstance(headers, dict):
                        for k, v in headers.items():
                            if k.lower() in ("host", ":authority"):
                                self.add(v, tech, "log")

    def log_line(self, line, tech, is_access, parsers, depth=0):
        line = line.strip()
        # Las pruebas de inventario anteriores no se usan para descubrir actividad.
        if not line or PROBE_RE.search(line):
            return
        if line.startswith("{") and depth <= 2:
            try:
                self.json_log(json.loads(line), tech, is_access, depth)
                return
            except (ValueError, TypeError, RecursionError):
                pass
        for parser in parsers:
            match = parser.match(line)
            if match:
                for name in match.groupdict().values():
                    self.add(name, tech, "log")
        # Solo campos Host/vhost explícitos, nunca URLs de Referer o upstream.
        # Retirar campos entre comillas para no interpretar contenido del request.
        if HTTP.search(line) or is_access or re.search(r'\brequest\s*:', line, re.I):
            unquoted = re.sub(r'"(?:\\.|[^"\\])*"', '""', line)
            # Campos nginx error 'host: "..."' suelen estar fuera del mensaje HTTP.
            for m in HOST_FIELD.finditer(line):
                prefix = line[:m.start()]
                if len(re.findall(r'(?<!\\)"', prefix)) % 2 == 0:
                    self.add(m.group(1), tech, "log")
            if HTTP.search(line) and (tech.endswith("Apache") or tech.endswith("Nginx")):
                # Formatos vhost habituales: dominio[:puerto] dirección cliente ... "GET ...".
                m = re.match(r'^(\S+)\s+(\S+)\s+', unquoted)
                if m:
                    try:
                        ipaddress.ip_address(m.group(2))
                        self.add(m.group(1), tech, "log")
                    except ValueError:
                        pass

    def lines(self, file):
        try:
            if file.suffix == ".gz":
                # Límite también sobre bytes descomprimidos (no descomprime archivos enormes).
                with gzip.open(file, "rb") as f:
                    data = f.read(self.limit_bytes)
            else:
                with file.open("rb") as f:
                    size = os.fstat(f.fileno()).st_size
                    f.seek(max(0, size - self.limit_bytes))
                    data = f.read(self.limit_bytes)
                    if size > self.limit_bytes:
                        data = data.partition(b"\n")[2]
            if b"\x00" not in data[:4096]:
                yield from deque(data.decode("utf-8", "replace").splitlines(), maxlen=self.a.lines)
        except (OSError, EOFError, ValueError):
            return

    def parse_log(self, path, tech, format_name=None):
        try:
            key = (str(path.resolve()), tech)
        except OSError:
            return
        if key in self.log_seen or not path.is_file():
            return
        self.log_seen.add(key)
        fmt = self.formats[tech].get(format_name)
        parsers = [self.log_regex(*fmt)] if fmt else []
        for prefix, tomcat_fmt in self.tomcat_patterns.get(tech, {}).items():
            if path.name.startswith(prefix):
                parsers.append(self.log_regex(*tomcat_fmt))
        # Tomcat suele registrar 'localhost_access_log' sin Host. No inventar nombres.
        is_access = bool(format_name) or bool(re.search(r'(?i)access|request', path.name))
        self.probe_paths[path] = (tech, is_access)
        for line in self.lines(path):
            self.log_line(line, tech, is_access, [p for p in parsers if p])

    def discover_logs(self):
        default = {
            "Nginx": ["/var/log/nginx", "/usr/local/nginx/logs"],
            "Apache": ["/var/log/apache2", "/var/log/httpd", "/usr/local/apache2/logs", "/opt/bitnami/apache/logs"],
            "Tomcat": ["/var/log/tomcat*", "/opt/tomcat*/logs", "/usr/local/tomcat*/logs"],
            "HAProxy": ["/var/log/haproxy.log*"],
            "Traefik": ["/var/log/traefik"],
            "Caddy": ["/var/log/caddy"],
            "Node.js": ["/root/.pm2/logs", "/home/*/.pm2/logs", "/var/log/nodejs", "/var/log/pm2"],
        }
        for tech, patterns in default.items():
            for pattern in patterns:
                for item in glob.glob(str(self.path(pattern))):
                    p = Path(item)
                    if p.is_dir():
                        self.probe_dirs.add((p, tech))
                    files = self.walk(p, 1, 500) if p.is_dir() else [p]
                    for file in files:
                        if re.search(r'(?i)access|error|request|catalina|\.log(?:\.|$)|_log(?:\.|$)', file.name):
                            self.log_paths[tech].append((file, None))
        for pair in self.a.log_dir:
            tech, sep, directory = pair.partition("=")
            if sep and tech in default:
                self.probe_dirs.add((self.path(directory), tech))
                for file in self.walk(self.path(directory), 2, 500):
                    self.log_paths[tech].append((file, None))
        for tech, records in self.log_paths.items():
            expanded = {}
            for path, fmt in records:
                self.probe_paths.setdefault(path, (tech, bool(fmt) or bool(re.search(r'(?i)access|request', path.name))))
                if path.parent not in (self.path("/var/log"), self.path("/")):
                    self.probe_dirs.add((path.parent, tech))
                for item in [path, *list(path.parent.glob(path.name + ".*"))[:30]]:
                    if item.is_file() and (item not in expanded or fmt):
                        expanded[item] = fmt
            def mtime(p):
                try:
                    return p.stat().st_mtime
                except OSError:
                    return 0
            for file in sorted(expanded, key=mtime, reverse=True)[:self.a.max_files]:
                self.parse_log(file, tech, expanded[file])

    def docker(self):
        if self.a.no_docker or self.root != Path("/") or not shutil.which("docker"):
            return
        ids = run(["docker", "ps", "-aq", "--no-trunc"]).splitlines()[:self.a.max_files]
        for cid in ids:
            if not re.fullmatch(r"[0-9a-f]{12,64}", cid):
                continue
            try:
                data = json.loads(run(["docker", "inspect", cid]))[0]
            except (ValueError, IndexError, TypeError):
                continue
            config = data.get("Config") or {}
            labels = config.get("Labels") or {}
            image = str(config.get("Image") or "").lower()
            name = str(data.get("Name") or "").lower()
            technology = next((tag for needle, tag in (
                ("nginx", "Nginx"), ("httpd", "Apache"), ("apache", "Apache"),
                ("tomcat", "Tomcat"), ("traefik", "Traefik"), ("caddy", "Caddy"),
                ("haproxy", "HAProxy"), ("node", "Node.js")) if needle in image or needle in name), None)
            tech = "Docker/" + technology if technology else "Docker"
            running = bool((data.get("State") or {}).get("Running"))
            container = str(data.get("Name") or cid[:12]).lstrip("/")
            if running:
                label = tech + " [" + container + "]"
                self.probe_containers[cid] = label
                self.docker_labels[label] = container
                self.docker_nodes[container.lower()].add(container)
                for network in ((data.get("NetworkSettings") or {}).get("Networks") or {}).values():
                    for alias in network.get("Aliases") or []:
                        if isinstance(alias, str):
                            self.docker_nodes[alias.lower()].add(container)
                    for field in ("IPAddress", "GlobalIPv6Address"):
                        address = ip_text(network.get(field))
                        if address and safe_address(address):
                            self.docker_ips[address].add(container)
                for internal, bindings in ((data.get("NetworkSettings") or {}).get("Ports") or {}).items():
                    if not internal.endswith("/tcp"):
                        continue
                    container_port = internal.split("/", 1)[0]
                    if not container_port.isdigit():
                        continue
                    cp = int(container_port)
                    for binding in bindings or []:
                        hp = str(binding.get("HostPort", ""))
                        if not hp.isdigit() or not 1 <= int(hp) <= 65535:
                            continue
                        # Un mapeo TCP no prueba que el protocolo sea HTTP.
                        blocked = cp in NON_WEB or bool(DB_IMAGE.search(image)) and cp not in COMMON_HTTP | COMMON_HTTPS
                        self.docker_bindings.append({"container": container, "image": str(config.get("Image") or ""),
                            "host": str(binding.get("HostIp") or "0.0.0.0"), "port": int(hp),
                            "container_port": cp, "blocked": blocked})
                        if not blocked:
                            self.web_ports["HTTPS" if cp in COMMON_HTTPS else "HTTP"].add(int(hp))
            for key, value in labels.items():
                if isinstance(value, str) and key.lower().startswith("traefik.") and key.lower().endswith(".rule"):
                    for host in traefik_hosts(value):
                        self.add(host, "Docker/Traefik", "configuración")
                        if running and normalize(host):
                            self.docker_domains[normalize(host)].add(container)
                elif key.lower() in ("caddy", "virtual.host", "virtual_host"):
                    for host in values(str(value)):
                        self.add(host, tech, "configuración")
                        if running and normalize(host):
                            self.docker_domains[normalize(host)].add(container)
            for entry in config.get("Env") or []:
                key, sep, v = entry.partition("=")
                if sep and key in APP_KEYS:
                    for host in values(v):
                        self.add(host, tech, "configuración")
                        if running and normalize(host):
                            self.docker_domains[normalize(host)].add(container)
            # Lee solo directorios de configuración montados en el host.
            map_dirs = {"/etc/nginx": "Nginx", "/etc/apache2": "Apache",
                        "/etc/httpd": "Apache", "/usr/local/apache2/conf": "Apache",
                        "/usr/local/tomcat/conf": "Tomcat", "/etc/traefik": "Traefik",
                        "/etc/caddy": "Caddy", "/usr/local/etc/haproxy": "HAProxy"}
            log_dirs = {"/var/log/nginx": "Nginx", "/var/log/apache2": "Apache",
                        "/var/log/httpd": "Apache", "/usr/local/tomcat/logs": "Tomcat",
                        "/var/log/traefik": "Traefik", "/var/log/caddy": "Caddy",
                        "/var/log/haproxy": "HAProxy"}
            for mount in data.get("Mounts") or []:
                dst = str(mount.get("Destination") or "")
                src = Path(str(mount.get("Source") or ""))
                if not src.is_absolute():
                    continue
                for destination, kind in map_dirs.items():
                    if dst == destination or dst.startswith(destination + "/"):
                        files = [src] if src.is_file() else self.walk(src, 2, 500)
                        for p in files:
                            if p.name == "Caddyfile" or p.suffix in (".conf", ".cfg", ".xml", ".yml", ".yaml", ".toml"):
                                self.config(p, "Docker/" + kind)
                        break
                for destination, kind in log_dirs.items():
                    if dst == destination or dst.startswith(destination + "/"):
                        for p in ([src] if src.is_file() else self.walk(src, 2, 300)):
                            if re.search(r'(?i)access|error|request|catalina|\.log(?:\.|$)|_log(?:\.|$)', p.name):
                                self.log_paths["Docker/" + kind].append((p, None))
                        break
            raw = run(["docker", "logs", "--tail", str(self.a.lines), cid], timeout=8, include_stderr=True)
            for line in raw[-self.limit_bytes:].splitlines():
                self.log_line(line, tech, False, [])

    def direct_targets(self, interfaces, context=None):
        """Candidatos locales reales: ss, Docker ports y configuración web.
        Los puertos sin relación con dominios se reportan por separado.
        """
        context = context or ssl.create_default_context()
        local_tls = ssl._create_unverified_context()  # Solo descubrimiento local sin credenciales.
        explicit_http, explicit_tls = set(self.a.direct_http_port), set(self.a.direct_https_port)
        configured = self.web_ports["HTTP"] | self.web_ports["HTTPS"]
        sockets, processes = defaultdict(set), defaultdict(set)
        for line in run(["ss", "-H", "-ltnp"], timeout=4).splitlines():
            parts = line.split(None, 5)
            if len(parts) < 5:
                continue
            host, sep, port = parts[3].rpartition(":")
            if not sep or not port.isdigit():
                continue
            port = int(port)
            sockets[port].add(host.strip("[]"))
            if len(parts) > 5:
                processes[port].update(re.findall(r'"([^"]+)"', parts[5]))
        # Algunas AMI tienen net-tools pero no ss/iproute2.
        if not sockets:
            for line in run(["netstat", "-lntp"], timeout=4).splitlines():
                parts = line.split()
                if len(parts) < 6 or parts[0] not in ("tcp","tcp6") or parts[5] != "LISTEN":
                    continue
                host, sep, port = parts[3].rpartition(":")
                if not sep or not port.isdigit():
                    continue
                port = int(port)
                sockets[port].add(host.strip("[]"))
                if len(parts) > 6 and "/" in parts[6]:
                    processes[port].add(parts[6].split("/",1)[1].rstrip(":"))
        bindings = defaultdict(list)
        for spec in self.docker_bindings:
            bindings[spec["port"]].append(spec)
        known_web_processes = {"nginx","apache2","httpd","node","nodejs","caddy","haproxy","traefik","gunicorn","uvicorn"}
        candidates = set(bindings) | explicit_http | explicit_tls
        for port, names in processes.items():
            if any(name.lower() in known_web_processes or name.lower().startswith("docker-prox") for name in names):
                candidates.add(port)
        candidates |= set(sockets) - NON_WEB
        candidates |= set(sockets) & (COMMON_HTTP | COMMON_HTTPS | configured)
        non_web_process = re.compile(r"(?i)^(?:sshd|systemd-resolv.*|mysqld|mariadbd|postgres.*|mongod|redis-server|memcached|rabbitmq.*|named|dnsmasq|smbd|rpcbind)$")
        candidates = {p for p in candidates if (p in bindings or p in explicit_http or p in explicit_tls
                      or p in configured or not processes.get(p)
                      or not all(non_web_process.match(n) for n in processes[p]))}
        # Si ss no está disponible se prueban solo los puertos web conocidos
        # de la configuración, no se recorre un rango de puertos.
        if not sockets:
            candidates |= configured
        ordered = sorted(interfaces, key=lambda x: (ipaddress.ip_address(x).is_loopback, ":" in x, x))

        def addresses_for(binds):
            selected = [a for a in ordered if (
                not binds or "*" in binds or a in binds
                or (":" not in a and "0.0.0.0" in binds)
                or (":" in a and "::" in binds))]
            return numeric_addresses(selected)

        def examine(port):
            specs = bindings[port]
            forced = port in explicit_http or port in explicit_tls
            eligible = [s for s in specs if not s["blocked"]]
            names = sorted({s["container"] for s in specs})
            binds = {s["host"] for s in eligible} if specs else sockets.get(port, set())
            row = {"Puerto host": port, "Bind": "; ".join(sorted(sockets.get(port, set()) | {s["host"] for s in specs})),
                   "Proceso": "; ".join(sorted(processes.get(port,set()))),
                   "Contenedor Docker": "; ".join(names),
                   "Puerto contenedor": "; ".join(str(x) for x in sorted({s["container_port"] for s in specs})),
                   "Imagen": "; ".join(sorted({s["image"] for s in specs})),
                   "HTTP": "NO_PROBADO", "HTTPS": "NO_PROBADO", "Clasificación": ""}
            if (specs and not eligible or not specs and port in NON_WEB) and not forced:
                row["Clasificación"] = "OMITIDO_PROTOCOLO_NO_WEB_PROBABLE"
                return row, []
            # No enviar HTTP a bindings de base de datos aunque coincidan en
            # número de puerto con otro contenedor web en otra dirección.
            if specs and not eligible and forced:
                binds = {s["host"] for s in specs}
            addresses = addresses_for(binds)
            if not addresses:
                row["Clasificación"] = "SIN_DIRECCION_LOCAL_ACCESIBLE"
                return row, []
            preferred_tls = (port in explicit_tls or port in COMMON_HTTPS or
                             any(s["container_port"] in COMMON_HTTPS for s in eligible)
                             or (port in self.web_ports["HTTPS"] and port not in self.web_ports["HTTP"]))
            protocols = ["HTTPS","HTTP"] if preferred_tls else ["HTTP","HTTPS"]
            selected = []
            for scheme in protocols:
                code = request_code("localhost", port, addresses, min(self.a.http_timeout,3),
                                    context if scheme == "HTTPS" else None, uuid.uuid4().hex)
                row[scheme] = code
                if code.isdigit():
                    selected.append((scheme,port,addresses))
                    row["Clasificación"] = "WEB_" + scheme + "_CONFIRMADO"
                    # Algunos servidores TLS responden 400 a HTTP plano.
                    if scheme == "HTTP" and code == "400" and protocols[0] == "HTTP":
                        continue
                    break
                # Certificado inválido confirma TLS, no que se trate de HTTP.
                if scheme == "HTTPS" and code == "CERTIFICADO_TLS_INVALIDO":
                    selected.append((scheme,port,addresses))
                    # Host "localhost" puede no coincidir con el certificado.
                    # Solo para identificar el protocolo en un servicio propio.
                    local_code = request_code("localhost", port, addresses,
                                              min(self.a.http_timeout,3), local_tls, uuid.uuid4().hex)
                    if local_code.isdigit():
                        row[scheme] = local_code
                        row["Clasificación"] = "WEB_HTTPS_CONFIRMADO_TLS_NO_VALIDADO"
                    else:
                        row["Clasificación"] = "TLS_PRESENTE_HTTP_NO_CONFIRMADO"
                    break
            if not row["Clasificación"]:
                row["Clasificación"] = "NO_CONFIRMADO_COMO_WEB"
            # Conservar el puerto explícito/configurado para una prueba por
            # dominio (por ejemplo un vhost TLS que rechaza localhost).
            for scheme, forced_ports in (("HTTP", explicit_http), ("HTTPS", explicit_tls)):
                if port in forced_ports and not any(t[0] == scheme for t in selected):
                    selected.append((scheme,port,addresses))
            if port in self.web_ports["HTTPS"] and not selected and not specs:
                selected.append(("HTTPS",port,addresses))
            if port in self.web_ports["HTTP"] and not selected and not specs:
                selected.append(("HTTP",port,addresses))
            return row, selected

        ranked = sorted(candidates, key=lambda p: (p not in (explicit_http | explicit_tls), p not in bindings, p not in (80,443), p not in (COMMON_HTTP | COMMON_HTTPS | configured), p))
        limit = self.a.max_service_ports
        with ThreadPoolExecutor(max_workers=min(self.a.http_workers,8)) as pool:
            for row, selected in pool.map(examine, ranked[:limit]):
                self.service_rows.append(row)
                for scheme,port,addresses in selected:
                    self.services[(scheme,port)] = addresses
        for port in ranked[limit:]:
            self.service_rows.append({"Puerto host":port,"Clasificación":"OMITIDO_LIMITE_SERVICIOS"})
        return [(scheme,port,addresses) for (scheme,port),addresses in self.services.items()]

    def domain_backends(self, domain, interfaces):
        """Relación declarada por proxy_pass; solo prueba endpoints propios."""
        refs = set(self.nginx_routes.get(domain, set()))
        for pattern, endpoints in self.nginx_routes.items():
            if pattern.startswith("*.") and domain.endswith(pattern[1:]):
                refs.update(endpoints)
        expanded = set()
        for host,port,scheme in refs:
            if host in self.nginx_upstreams:
                for member in self.nginx_upstreams[host]:
                    ep = endpoint_parts(member,scheme)
                    if ep:
                        expanded.add(ep)
                    else:
                        expanded.add(("DINAMICO/UNIX",0,scheme))
            else:
                expanded.add((host,port,scheme))
        descriptions, containers, targets = set(), set(), []
        for host,port,scheme in expanded:
            if not port:
                descriptions.add("proxy_pass dinámico / socket UNIX (sin prueba directa)")
                continue
            printable = "["+host+"]" if ":" in host else host
            descriptions.add(scheme.lower()+"://"+printable+":"+str(port))
            ip = ip_text(host)
            associated = self.docker_ips.get(ip, set()) | self.docker_nodes.get(host, set())
            candidates = set()
            is_host = host == "localhost" or ip in interfaces
            if is_host:
                for s in self.docker_bindings:
                    if s["port"] == port and (s["host"] in {"0.0.0.0","::",""} or s["host"] == ip or host == "localhost" and s["host"] in {"127.0.0.1","::1"}):
                        associated.add(s["container"])
                candidates.update({"127.0.0.1","::1"} & interfaces if host == "localhost" else {ip})
            elif ip and ip in self.docker_ips:
                candidates.add(ip)
            elif len(associated) == 1:
                candidates.update(a for a, owners in self.docker_ips.items() if owners & associated)
            containers.update(associated)
            if port not in NON_WEB and candidates:
                addresses = numeric_addresses(sorted(candidates))
                if addresses:
                    targets.append((scheme,port,addresses))
        return descriptions, containers, targets

    def domain_direct_targets(self, domain, direct, interfaces, backend_targets):
        """No atribuir un puerto genérico a un dominio solo por dar HTTP 200."""
        primary = {("HTTP",80),("HTTPS",443)} | self.nginx_listeners.get(domain,set())
        forced = {("HTTP",p) for p in self.a.direct_http_port} | {("HTTPS",p) for p in self.a.direct_https_port}
        related = self.docker_domains.get(domain,set())
        mapped_ports = {b["port"] for b in self.docker_bindings if b["container"] in related and not b["blocked"]}
        selected = list(backend_targets)
        for scheme,port,addresses in direct:
            if ((scheme,port) in primary | forced or port in mapped_ports
                    or self.a.probe_all_web_ports):
                selected.append((scheme,port,addresses))
        unique = []
        seen = set()
        for scheme,port,addresses in selected:
            key = scheme,port,tuple(addresses)
            if key not in seen and sum(t[0] == scheme for t in unique) < self.a.max_direct_ports:
                seen.add(key)
                unique.append((scheme,port,addresses))
        return unique

    def write_ports_csv(self):
        if not self.a.ports_csv:
            return
        columns = ["Puerto host","Bind","Proceso","Contenedor Docker","Puerto contenedor",
                   "Imagen","HTTP","HTTPS","Clasificación"]
        with open(self.a.ports_csv,"w",encoding="utf-8",newline="") as f:
            writer = csv.DictWriter(f,fieldnames=columns,lineterminator="\n")
            writer.writeheader()
            writer.writerows(sorted(self.service_rows,key=lambda row: row["Puerto host"]))

    def current_log_files(self):
        """Archivos regulares existentes, incluyendo nuevos accesos o rotaciones."""
        paths = dict(self.probe_paths)
        for directory, tech in self.probe_dirs:
            for p in self.walk(directory, 0, min(500, self.a.max_files * 5)):
                if re.search(r'(?i)access|request|\.log(?:\.|$)|_log(?:\.|$)', p.name):
                    paths.setdefault(p, (tech, bool(re.search(r'(?i)access|request', p.name))))
        # Mantiene formatos de acceso explícitos en logs rotados.
        for p, meta in list(self.probe_paths.items()):
            if meta[1]:
                for rotated in list(p.parent.glob(p.name + ".*"))[:30]:
                    if rotated.is_file():
                        paths[rotated] = meta
        valid = defaultdict(list)
        for p, (tech, access) in paths.items():
            try:
                s = p.stat()
                if stat.S_ISREG(s.st_mode) and p.suffix != ".gz":
                    valid[tech].append((s.st_mtime_ns, p, access, s))
            except (OSError, ValueError):
                continue
        result = {}
        for tech, entries in valid.items():
            for _, p, access, s in sorted(entries, key=lambda x: x[0], reverse=True)[:self.a.max_files]:
                result[p] = (tech, access, s)
        return result

    def baseline_logs(self):
        offsets = {}
        for _, _, s in self.current_log_files().values():
            offsets[(s.st_dev, s.st_ino)] = s.st_size
        return offsets

    @staticmethod
    def match_probe_lines(text, tech, access, expected, found):
        for line in text.splitlines():
            # Para logs mixtos (Docker, PM2, etc.) exige evidencia de solicitud
            # y código de estado; para access logs explícitos basta el UUID.
            if "probe_id=" not in line.lower():
                continue
            haproxy_access = (tech.endswith("HAProxy") and HTTP.search(line) and
                              re.search(r'\b-?\d+/-?\d+/-?\d+/-?\d+/-?\d+\s+[1-5]\d{2}\s+\d+', line))
            if not access and not ACCESS_STATUS.search(line) and not haproxy_access:
                continue
            for marker in PROBE_RE.findall(line):
                marker = marker.lower()
                if marker in expected:
                    found[marker].add(tech)

    def scan_probe_files(self, offsets, expected, found):
        for file, (tech, access, _) in self.current_log_files().items():
            try:
                with file.open("rb") as f:
                    s = os.fstat(f.fileno())
                    if not stat.S_ISREG(s.st_mode):
                        continue
                    key = (s.st_dev, s.st_ino)
                    start = offsets.get(key, 0)
                    if s.st_size < start:  # copytruncate o rotación
                        start = 0
                    pos = max(start, s.st_size - self.limit_bytes)
                    if s.st_size <= pos:
                        continue
                    f.seek(pos)
                    data = f.read(s.st_size - pos)
                    if pos > start:  # se saltaron bytes por el límite; rompe la primera línea
                        n = data.find(b"\n")
                        if n >= 0:
                            pos += n + 1
                            data = data[n+1:]
                    final_newline = data.rfind(b"\n")
                    # Mantener una línea incompleta para la próxima lectura.
                    if final_newline < 0:
                        continue
                    offsets[key] = pos + final_newline + 1
                    self.match_probe_lines(data[:final_newline+1].decode("utf-8", "replace"),
                                           tech, access, expected, found)
            except (OSError, ValueError):
                continue

    def scan_probe_docker(self, since, expected, found):
        def fetch(pair):
            cid, tech = pair
            raw = run(["docker", "logs", "--since", str(since),
                       "--tail", str(self.a.lines), cid], timeout=6, include_stderr=True)
            return tech, raw[-self.limit_bytes:]
        if self.probe_containers:
            with ThreadPoolExecutor(max_workers=min(self.a.http_workers, 8)) as pool:
                for tech, raw in pool.map(fetch, self.probe_containers.items()):
                    self.match_probe_lines(raw, tech, False, expected, found)

    def correlate(self, offsets, since, probes):
        found = defaultdict(set)
        expected = {p["id"] for p in probes}
        if not expected:
            return found
        deadline = time.monotonic() + self.a.log_wait
        # Archivos se leen incrementalmente; Docker solo al comienzo y al final.
        self.scan_probe_files(offsets, expected, found)
        self.scan_probe_docker(since, expected, found)
        while not expected.issubset(found) and time.monotonic() < deadline:
            time.sleep(min(1, max(0, deadline - time.monotonic())))
            self.scan_probe_files(offsets, expected, found)
        if self.probe_containers and not expected.issubset(found):
            self.scan_probe_docker(since, expected, found)
        self.scan_probe_files(offsets, expected, found)
        return found

    def probe_domain(self, domain, instance_ips, aliases, direct, context):
        if domain.startswith("*."):
            return {"domain": domain, "dns": "OMITIDO_COMODIN", "public": [], "direct": [],
                    "skip": "OMITIDO_COMODIN"}
        if self.a.no_http_check:
            return {"domain": domain, "dns": "NO_CONSULTADO", "public": [], "direct": [],
                    "skip": "NO_CONSULTADO"}
        addresses, dns = dns_details(domain, instance_ips, aliases)
        public = []
        local = []
        for scheme, port in (("HTTP", 80), ("HTTPS", 443)):
            if not addresses:
                public.append({"scheme": scheme, "port": port, "code": "ERROR_DNS/O_DESTINO_BLOQUEADO", "id": ""})
                continue
            marker = uuid.uuid4().hex
            code = request_code(domain, port, addresses, self.a.http_timeout,
                                context if scheme == "HTTPS" else None, marker)
            public.append({"scheme": scheme, "port": port, "code": code, "id": marker})
        for scheme, port, candidates in direct:
            marker = uuid.uuid4().hex
            code = request_code(domain, port, candidates, self.a.http_timeout,
                                context if scheme == "HTTPS" else None, marker)
            local.append({"scheme": scheme, "port": port, "code": code, "id": marker,
                          "candidates": sorted({a[3][0] for a in candidates})})
        return {"domain": domain, "dns": dns, "public": public, "direct": local, "skip": ""}

    @staticmethod
    def log_summary(probes, found, direct=False, empty="NO_CONFIRMADO"):
        if not probes:
            return empty
        result = []
        for p in probes:
            prefix = p["scheme"] + (":" + str(p["port"]) if direct else "")
            if direct and p.get("candidates") and len(p["candidates"]) == 1:
                prefix += "@" + p["candidates"][0]
            evidence = found.get(p["id"], set())
            if evidence:
                value = "Sí (" + ", ".join(sorted(evidence)) + ")"
            elif not p["id"] or p["code"] in ("CONEXION_RECHAZADA", "CERTIFICADO_TLS_INVALIDO", "ERROR_TLS"):
                value = "NO_CONFIRMADO (" + p["code"] + ")"
            else:
                value = "NO_CONFIRMADO"
            if direct and p["code"].isdigit():
                value += " [HTTP " + p["code"] + "]"
            result.append(prefix + "=" + value)
        return "; ".join(result)

    @staticmethod
    def compact_dns(value):
        marker = "ELB (CNAME/Alias): "
        if marker in value:
            # Preservar el FQDN, no las IP transitorias del balanceador.
            return "ELB: " + value.split(marker, 1)[1].split("; ", 1)[0]
        if "ELB (CNAME/Alias)" in value:
            return "ELB (nombre no identificado)"
        if "CloudFront (CNAME/Alias)" in value:
            return "CloudFront"
        if value.startswith("Sí (IP coincide)"):
            return "IP EC2"
        if value.startswith("Parcial"):
            return "Coincidencia parcial"
        if value.startswith("SIN_A_AAAA"):
            return "Sin DNS"
        if value.startswith("SIN_IP_INSTANCIA"):
            return "Sin IP EC2 para comparar"
        if value == "OMITIDO_COMODIN":
            return "Comodín"
        if value == "NO_CONSULTADO":
            return "No consultado"
        return "Otro destino" if value.startswith("No coincide") else value

    @staticmethod
    def compact_codes(probes, empty="No probado"):
        codes = {p["scheme"]: p["code"] for p in probes}
        return " / ".join(codes.get(s, empty) for s in ("HTTP", "HTTPS"))

    @staticmethod
    def technologies(sources, docker=False):
        names = set()
        for source in sources:
            name = source.split(" (", 1)[0].split(" [", 1)[0]
            if name.startswith("Docker/"):
                names.update(("Docker", name.split("/", 1)[1]))
            elif name:
                names.add(name)
        if docker:
            names.add("Docker")
        ordered = sorted(names, key=lambda x: (x == "Docker", x.lower()))
        return " + ".join(ordered) or "Web"

    def web_service_rows(self):
        # Un código de respuesta HTTP válido, no solamente un puerto TCP o TLS.
        return [row for row in self.service_rows if any(
            str(row.get(s,"")).isdigit() for s in ("HTTP", "HTTPS"))]

    def covered_ports(self, domain, sources, backend_targets, public_containers,
                      interfaces, web_rows):
        """Puertos vinculados por configuración o evidencia pública del contenedor.
        Una respuesta genérica o un GET directo a un vhost por defecto no basta.
        """
        covered = set()
        known = set(self.docker_domains.get(domain, set())) | public_containers
        rows = {r["Puerto host"]: r for r in web_rows}
        for scheme, port, addresses in backend_targets:
            for addr in addresses:
                ip = ip_text(addr[3][0])
                if ip in interfaces:
                    for b in self.docker_bindings:
                        host = b["host"]
                        if b["port"] == port and not b["blocked"] and (
                            host in ("", "*") or host == ip
                            or host == "0.0.0.0" and ":" not in ip
                            or host == "::" and ":" in ip):
                            covered.add((port, b["container"]))
                    if port in rows and not rows[port].get("Contenedor Docker"):
                        covered.add((port, ""))
                # Puerto interno de un contenedor, distinto del publicado.
                for b in self.docker_bindings:
                    if (not b["blocked"] and b["container_port"] == port
                            and b["container"] in self.docker_ips.get(ip,set())):
                        covered.add((b["port"], b["container"]))
        # Si se conoce el contenedor por dominio o log público y existe un
        # único puerto web publicado, no crear una fila duplicada para este.
        for name in known:
            ports = {b["port"] for b in self.docker_bindings
                     if not b["blocked"] and b["container"] == name and b["port"] in rows}
            if len(ports) == 1:
                covered.add((next(iter(ports)), name))
        # El listener Nginx declarado es una entrada, no un backend.
        nginx_config = any(s == "Nginx (configuración)" for s in sources)
        if nginx_config:
            listeners = self.nginx_listeners.get(domain,set()) or {("HTTP",80)}
            for _, port in listeners:
                row = rows.get(port)
                if row and not row.get("Contenedor Docker") and "nginx" in row.get("Proceso","").lower():
                    covered.add((port, ""))
        # Otros frontends con vhost declarado: puertos estándar y proceso
        # compatible (no deducir que un puerto Docker es el del dominio).
        for tech, patterns in (("Apache",("apache2","httpd")), ("Caddy",("caddy",)),
                               ("HAProxy",("haproxy",)), ("Traefik",("traefik",))):
            if tech + " (configuración)" in sources:
                for port in (80,443):
                    row = rows.get(port)
                    if row and not row.get("Contenedor Docker") and any(
                            p in row.get("Proceso","").lower() for p in patterns):
                        covered.add((port,""))
        return covered

    def unassociated_rows(self, web_rows, covered):
        for row in sorted(web_rows, key=lambda r: r["Puerto host"]):
            port = row["Puerto host"]
            names = set(filter(None, row.get("Contenedor Docker","").split("; ")))
            # El resultado de la prueba genérica está agregado por puerto.
            # Si varios contenedores comparten dicho puerto en distintas IP,
            # no imputar a cada uno el código de otro: mostrar el grupo.
            eligible = [b for b in self.docker_bindings if b["port"] == port and not b["blocked"]]
            if names:
                remaining = {b["container"] for b in eligible if (port,b["container"]) not in covered}
                if not remaining:
                    continue
                bindings = sorted({str(b["host"] or "*") + ":" + str(port) + " → "
                                    + b["container"] + ":" + str(b["container_port"])
                                    for b in eligible if b["container"] in remaining})
                backend = "; ".join(bindings)
                technology = "Docker"
                if len({b["container"] for b in eligible}) > 1 or len({b["host"] for b in eligible}) > 1 and len(remaining) > 1:
                    backend += " (respuesta por puerto; contenedor no confirmado)"
            else:
                if (port,"") in covered:
                    continue
                backend = "Puerto " + str(port)
                if row.get("Bind"):
                    backend += " (" + row["Bind"] + ")"
                process = row.get("Proceso","").lower()
                technology = next((tech for token,tech in (
                    ("nginx","Nginx"),("apache","Apache"),("httpd","Apache"),
                    ("node","Node.js"),("java","Java"),("python","Python"),
                    ("gunicorn","Python"),("uvicorn","Python"),("caddy","Caddy"),
                    ("haproxy","HAProxy"),("traefik","Traefik"),("docker-prox","Docker"))
                    if token in process), "Web")
            codes = " / ".join(str(row.get(s,"No probado")) for s in ("HTTP","HTTPS"))
            if row.get("Clasificación") == "WEB_HTTPS_CONFIRMADO_TLS_NO_VALIDADO":
                codes += " (TLS local no validado)"
            yield ["No identificado", codes, "—", technology, backend, "Por validar"]

    def output(self):
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(["Dominio", "HTTP/HTTPS", "Destino DNS", "Tecnología",
                         "Backend / Contenedor", "Validación EC2"])
        sys.stdout.flush()
        items = sorted(self.results.items())
        context = ssl.create_default_context()
        interfaces = local_interfaces() if self.root == Path("/") and not self.a.no_http_check else set()
        instance_ips = set(interfaces) | {ip_text(x) for x in self.a.instance_ip}
        instance_ips.discard(None)
        if self.root == Path("/") and not self.a.no_imds and not self.a.no_http_check:
            instance_ips |= imds_addresses()
        aliases = route53_aliases([d for d, _ in items if not d.startswith("*.")]) if self.a.route53 and not self.a.no_http_check else {}
        direct = self.direct_targets(interfaces, context) if interfaces and not self.a.no_http_check else []
        self.write_ports_csv()
        web_rows = self.web_service_rows()
        associations = {}
        for domain, _ in items:
            backend, containers, backend_targets = self.domain_backends(domain,interfaces)
            domain_direct = self.domain_direct_targets(domain,direct,interfaces,backend_targets) if interfaces and not self.a.no_http_check else []
            associations[domain] = (backend, containers, backend_targets, domain_direct)
        since = int(time.time())
        offsets = self.baseline_logs()
        with ThreadPoolExecutor(max_workers=self.a.http_workers) as pool:
            results = list(pool.map(lambda item: self.probe_domain(
                item[0], instance_ips, aliases, associations[item[0]][3], context), items))
        probes = [p for row in results for p in row["public"] + row["direct"] if p["id"]]
        found = self.correlate(offsets, since, probes)
        covered = set()
        for (domain, sources), result in zip(items, results):
            backend, containers, backend_targets, _ = associations[domain]
            # Correlación individual por UUID, no coincidencia histórica.
            public_sources = {s for p in result["public"] if p["id"] for s in found.get(p["id"],set())}
            direct_sources = {s for p in result["direct"] if p["id"] for s in found.get(p["id"],set())}
            public_containers = {self.docker_labels[s] for s in public_sources if s in self.docker_labels}
            direct_containers = {self.docker_labels[s] for s in direct_sources if s in self.docker_labels}
            configured = set(containers) | set(self.docker_domains.get(domain,set()))
            # Una prueba directa a un puerto genérico no establece el enrutamiento público.
            docker_text = ["Docker: " + name for name in sorted(configured | public_containers)]
            docker_text += ["Docker: " + name + " (solo GET directo)"
                            for name in sorted(direct_containers - configured - public_containers)]
            backend_text = "; ".join(sorted(backend) + docker_text) or "Por identificar"
            if public_sources:
                status = "Confirmado"
            elif direct_sources:
                status = "Confirmado localmente"
            elif result["skip"]:
                status = "Por validar"
            else:
                status = "No confirmado"
            covered.update(self.covered_ports(domain,sources,backend_targets,
                                              public_containers,interfaces,web_rows))
            writer.writerow([domain, self.compact_codes(result["public"],result["skip"] or "No probado"),
                             self.compact_dns(result["dns"]),
                             self.technologies(sources | public_sources | direct_sources,
                                               bool(configured | public_containers | direct_containers)),
                             backend_text, status])
            sys.stdout.flush()
        # Incluso si no se detectó ningún dominio, mostrar los servicios web.
        for row in self.unassociated_rows(web_rows,covered):
            writer.writerow(row)
            sys.stdout.flush()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lines", type=int, default=10000, help="Máximo de líneas por archivo o contenedor (def. 10000)")
    p.add_argument("--max-mb", type=int, default=8, help="Máximo de MiB leídos por archivo de log (def. 8)")
    p.add_argument("--max-files", type=int, default=60, help="Máximo de archivos recientes por tecnología y contenedores (def. 60)")
    p.add_argument("--app-dir", action="append", default=[], help="Ruta adicional de proyectos Node.js; repetible")
    p.add_argument("--log-dir", action="append", default=[], metavar="TECNOLOGIA=RUTA", help="Directorio adicional de logs; repetible. Ej. Nginx=/srv/logs")
    p.add_argument("--no-docker", action="store_true", help="Omitir inspección Docker")
    p.add_argument("--http-timeout", type=float, default=5, help="Timeout de conexión/lectura por servicio en segundos (def. 5)")
    p.add_argument("--http-workers", type=int, default=8, help="Dominios consultados simultáneamente (def. 8; máx. 32)")
    p.add_argument("--no-http-check", action="store_true", help="No ejecutar solicitudes HTTP/HTTPS; conservar la columna")
    p.add_argument("--log-wait", type=float, default=15, help="Segundos de espera después de las pruebas para correlación de logs (def. 15)")
    p.add_argument("--instance-ip", action="append", default=[], help="IP adicional de la instancia para comparar DNS; repetible")
    p.add_argument("--no-imds", action="store_true", help="Omitir consulta de direcciones propias mediante IMDSv2")
    p.add_argument("--route53", action="store_true", help="Consultar Alias/CNAME de Route 53 y mostrar el DNS del ELB (requiere AWS CLI y permisos de lectura)")
    p.add_argument("--direct-http-port", action="append", type=int, default=[], help="Puerto HTTP backend adicional; repetible")
    p.add_argument("--direct-https-port", action="append", type=int, default=[], help="Puerto HTTPS backend adicional; repetible")
    p.add_argument("--max-direct-ports", type=int, default=8, help="Máximo de pruebas directas por protocolo y dominio (def. 8)")
    p.add_argument("--max-service-ports", type=int, default=128, help="Límite de puertos locales evaluados en descubrimiento (def. 128)")
    p.add_argument("--ports-csv", help="Guardar inventario independiente de puertos y contenedores en un CSV")
    p.add_argument("--probe-all-web-ports", action="store_true",
                   help="Probar también cada puerto web detectado para cada dominio (no demuestra asociación)")
    p.add_argument("--root", default="/", help="Raíz de un sistema local o imagen montada (def. /)")
    a = p.parse_args()
    if min(a.lines, a.max_mb, a.max_files) < 1:
        p.error("Los límites deben ser mayores que cero")
    if not 0 < a.http_timeout <= 120 or not 1 <= a.http_workers <= 32:
        p.error("--http-timeout debe estar entre 0 y 120 segundos; --http-workers entre 1 y 32")
    if not 0 <= a.log_wait <= 300 or not 1 <= a.max_direct_ports <= 16:
        p.error("--log-wait debe estar entre 0 y 300 segundos; --max-direct-ports entre 1 y 16")
    if not 1 <= a.max_service_ports <= 512:
        p.error("--max-service-ports debe estar entre 1 y 512")
    if any(not 1 <= port <= 65535 for port in a.direct_http_port + a.direct_https_port):
        p.error("Los puertos directos deben estar entre 1 y 65535")
    if any(ip_text(value) is None for value in a.instance_ip):
        p.error("--instance-ip debe ser una dirección IPv4 o IPv6 válida")
    a.root = str(Path(a.root).resolve())
    for item in a.log_dir:
        if "=" not in item or item.split("=", 1)[0] not in {"Nginx", "Apache", "Tomcat", "Node.js", "HAProxy", "Traefik", "Caddy"}:
            p.error("--log-dir debe tener formato TECNOLOGIA=RUTA con tecnología soportada")
    inv = Inventory(a)
    inv.discover_config()
    inv.node_config()
    inv.docker()
    inv.discover_logs()
    inv.output()


if __name__ == "__main__":
    main()
