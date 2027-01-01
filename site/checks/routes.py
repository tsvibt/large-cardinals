"""Check every file of a build over HTTP: bytes, headers, refusals, sources, links. Used by run.py.

Follows verify.py of the first version (OpenAI Codex, GPT model). Rewritten for the static site by
Claude (claude-opus-5-6), 31 December 2026.
"""
import hashlib
import html
import http.client
import json
import posixpath
import re
from pathlib import Path
from urllib.parse import urlsplit

import switched
from preview import HOST, PREFIX

SITE = Path(__file__).resolve().parents[1]
MIME = {"html": "text/html", "css": "text/css", "js": "application/javascript", "mjs": "application/javascript", "json": "application/json",
        "svg": "image/svg+xml", "png": "image/png", "jpg": "image/jpeg", "webp": "image/webp", "woff2": "font/woff2",
        "txt": "text/plain", "md": "text/plain", "pdf": "application/pdf", "ico": "image/x-icon"}


def check(value, message):
    if not value:
        raise AssertionError(message)


def run(port, build, public, ready=True):
    """`build` is the folder with site/ and MANIFEST.sha256, `public` the switch it was made with. `ready` is False for a
    build that is only a test of the switch (switched.py). Returns the lines of a short report."""
    kinds = {}

    def get(path, expected=200, method="GET"):
        connection = http.client.HTTPConnection(HOST, port, timeout=10)
        connection.putrequest(method, path, skip_accept_encoding=True)
        connection.endheaders()
        response = connection.getresponse()
        body = response.read()
        connection.close()
        check(response.status == expected, f"{method} {path}: {response.status}, not {expected}")
        base = f"http://{HOST}:{port}{PREFIX}"
        check(response.getheader("Content-Security-Policy") ==
              f"default-src 'none'; script-src {base}; style-src {base}; img-src {base} data:; font-src {base}; "
              f"connect-src {base}; base-uri 'none'; form-action 'none'; frame-ancestors 'none'", path + ": policy")
        check(response.getheader("X-Content-Type-Options") == "nosniff" and response.getheader("Referrer-Policy") == "no-referrer", path + ": headers")
        check([response.getheader(h) for h in ("X-Frame-Options", "Cross-Origin-Resource-Policy", "Cache-Control")] == ["DENY", "same-origin", "max-age=300"], path + ": headers")
        kinds[path] = response.getheader("Content-Type")
        check(method != "HEAD" or not body, path + ": body after HEAD")
        return body

    listed = dict(reversed(line.split("  ", 1)) for line in (build / "MANIFEST.sha256").read_text().splitlines())
    present = {str(p.relative_to(build)) for p in (build / "site").rglob("*") if not p.is_dir()}
    check(present == set(listed), "the manifest and the folder differ: " + ", ".join(sorted(present ^ set(listed))))
    served = {}
    for name, digest in listed.items():
        body = get(PREFIX + name.removeprefix("site/"))
        check(hashlib.sha256(body).hexdigest() == digest, name + ": bytes differ from the manifest")
        get(PREFIX + name.removeprefix("site/"), method="HEAD")
        served[name.removeprefix("site/")] = body
        check(kinds[PREFIX + name.removeprefix("site/")].split(";")[0] == MIME[name.rsplit(".", 1)[-1]], name + ": content type")
    check(get(PREFIX) == served["index.html"], "the folder address gives index.html")
    for path in ["/", "/index.html", PREFIX + "../MANIFEST.sha256", PREFIX + "%2e%2e/MANIFEST.sha256", PREFIX + "app/../../SECURITY.md",
                 PREFIX + ".hidden", PREFIX + "app/", PREFIX + "app", PREFIX + "review/", PREFIX + "review", PREFIX + "note/", PREFIX + "note", PREFIX + "note/unknown.html", PREFIX + "index.html/", PREFIX + "data/sources", PREFIX + "data/principles/unknown.json",
                 PREFIX + "/etc/hosts", PREFIX + "app%2fapp.js%00", "/_cardinalsx/index.html"]:
        get(path, 404)
    for method in ["POST", "PUT", "DELETE", "PATCH", "OPTIONS"]:
        get(PREFIX, 405, method)
    report = [f"{len(listed)} files served with the exact bytes of the manifest and the exact headers; paths outside the folder and other methods refused"]

    health = json.loads(served["data/health.json"])
    site = json.loads(served["data/site.json"])
    check(health["ok"] and health["stamp"] == site["stamp"] and health["files"] == len(listed), "health.json")
    where = json.loads((SITE / "data/source-map.json").read_text())
    check(set(where) == set(site["sources"]), "source ids")
    with_text = 0
    for key, entry in where.items():
        source = site["sources"][key]
        if entry["public_path"] is None:
            check("page" not in source, key + ": not published, so no page")
        else:
            with_text += 1
            check(source.get("page") == f"note/{key}.html" and source["page"] in served, key + ": page")
            page = served[source["page"]].decode()
            check(page.count("not peer reviewed.") >= 1, key + ": status of the page")
            check(page.count('class="later"') == ("later" in source), key + ": later results")
    report.append(f"{len(where)} sources, {with_text} with a page")
    lean = json.loads((SITE / "data/sources.json").read_text())
    check("internalize" in lean["mahloNote"]["branch"] and lean["internal"]["commit"] == lean["mahloNote"]["commit"], "sources of the Lean retry")
    report.append(switched.links(served, public, ready))

    zoom = '<script src="../app/zoom.js"></script>'
    check(served["index.html"].index(b"zoom.js") < served["index.html"].index(b"app/app.js"), "zoom first")
    pages = {name: body.decode() for name, body in served.items() if name.startswith(("review/", "note/"))}
    notes = {source["page"] for source in site["sources"].values() if "page" in source}
    check({f"review/{slug}.html" for slug in site["pages"]} | notes == set(pages), "reading pages and notes")
    raw = {name: body.count('<code class="tex">') for name, body in pages.items()}
    check(sum(raw.values()) <= 30, f"{sum(raw.values())} formulas shown as TeX source, more than 30")
    # Outside code, and outside the TeX that a formula carries along, no dollar sign and no TeX command is left.
    for name, body in pages.items():
        words = html.unescape(re.sub(r"<[^>]+>", "", re.sub(r"<(annotation|script|code|pre)\b.*?</\1>", "", body, flags=re.S)))
        left = re.search(r".{0,40}(?:\$|\\[A-Za-z]+).{0,40}", words)
        check(not left, f"{name}: TeX source in the text: {left and left[0]}")
    # A sign between two brackets, as in (a*b)*(a*c), keeps its space. Only a sign that stands for itself has none.
    for name, body in served.items():
        if name.startswith(("review/", "note/")):
            tight = re.search(r'\)</mo><mo lspace="0" rspace="0">[^<|]*</mo><mo[^>]*>\(', body.decode())
        elif name.startswith("data/principles/"):
            tight = re.search(r'"\)"\],\s*\["mo",\s*\{"lspace":\s*"0",\s*"rspace":\s*"0"\},\s*"[^"|]*"\],\s*\["mo",[^\]]*"\("', body.decode())
        else:
            continue
        check(not tight, f"{name}: a sign without space between two formulas: {tight and tight[0]}")
    for name, body in pages.items():
        check(body.count(zoom) == 1 and "<script" not in body.replace(zoom, ""), name + ": scripts")
        # Where the text comes from is said in plain words at the foot, without the branch and path of the original.
        foot = body.partition('<div id="about-this-text">')[2]
        check(body.count('class="provenance"') == 1 == body.count('class="status"') and "Provenance." not in body and "branch cardinals/" not in body, name + ": origin of the text")
        check(foot and not re.search(r"\]\(|\]\[|\*\*", foot), name + ": Markdown left at the foot")
        for link in re.findall(r'href="([^"]+)"', body):
            parts = urlsplit(link)
            if parts.scheme == "https" or re.match(r"\.\./(?:$|#|app/)", link):
                continue
            check(not parts.scheme and not parts.netloc, name + ": " + link)
            target = posixpath.normpath(posixpath.join(posixpath.dirname(name), parts.path)) if parts.path else name
            check(target in pages and (not parts.fragment or f'id="{parts.fragment}"' in pages[target]), name + ": " + link)
    report.append(f"{len(pages) - len(notes)} reading pages and {len(notes)} notes, {sum(raw.values())} formulas as TeX source, internal links and sections present")
    check(not any(b"/api/" in body for name, body in served.items() if name.startswith(("app/", "index"))), "a route of the old server")
    return report
