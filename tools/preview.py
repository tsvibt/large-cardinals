"""Serve a build of the atlas on this computer the way the web server serves it.

    python3 tools/preview.py BUILD_FOLDER [--port 8871]

BUILD_FOLDER is the folder that holds index.html (or the folder above it, with site/ inside). The pages are at
/_cardinals/ and carry the same security headers as on the web server, with the address of this preview in place of the
public one. Only GET and HEAD are answered, only to this computer, and only for regular files inside the folder. Names
start with a letter or digit and use only letters, digits, dot, underscore and dash; only the types below are served. A
folder address needs the slash at its end and an index.html in the folder. Everything else is refused.
Standard library only. Written by Claude (claude-opus-5-6), 31 December 2026.
"""
import argparse
import re
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import unquote, urlsplit

HOST = "127.0.0.1"  # this computer only
PREFIX = "/_cardinals/"
TYPES = {
    "html": "text/html; charset=utf-8", "css": "text/css; charset=utf-8", "js": "application/javascript; charset=utf-8",
    "mjs": "application/javascript; charset=utf-8", "json": "application/json; charset=utf-8", "svg": "image/svg+xml",
    "png": "image/png", "jpg": "image/jpeg", "webp": "image/webp", "woff2": "font/woff2",
    "txt": "text/plain; charset=utf-8", "md": "text/plain; charset=utf-8", "pdf": "application/pdf", "ico": "image/x-icon",
}
NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*\Z")


def policy(base):
    return (f"default-src 'none'; script-src {base}; style-src {base}; img-src {base} data:; font-src {base}; "
            f"connect-src {base}; base-uri 'none'; form-action 'none'; frame-ancestors 'none'")


class Handler(BaseHTTPRequestHandler):
    server_version, sys_version = "preview", ""
    protocol_version = "HTTP/1.1"

    def find(self):
        """The file a request names, or None."""
        path = unquote(urlsplit(self.path).path)
        if not path.startswith(PREFIX):
            return None
        rest = path[len(PREFIX):]
        if rest == "" or rest.endswith("/"):
            rest += "index.html"
        parts = rest.split("/")
        if not all(NAME.match(part) for part in parts) or parts[-1].rsplit(".", 1)[-1] not in TYPES:
            return None
        root = self.server.root
        file = root.joinpath(*parts)
        if not file.is_file() or file.resolve() != file or root not in file.parents:
            return None
        return file

    def answer(self, status, body, kind, head=False):
        self.send_response(status)
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Content-Security-Policy", policy(f"http://{HOST}:{self.server.server_port}{PREFIX}"))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header("Cache-Control", "max-age=300")
        if status == 405:
            self.send_header("Allow", "GET, HEAD")
            self.send_header("Connection", "close")
            self.close_connection = True
        self.end_headers()
        if not head:
            self.wfile.write(body)

    def do_GET(self, head=False):
        file = self.find()
        if file is None:
            return self.answer(404, b"not found\n", TYPES["txt"], head)
        self.answer(200, file.read_bytes(), TYPES[file.suffix[1:]], head)

    def do_HEAD(self):
        self.do_GET(head=True)

    def refuse(self):
        self.answer(405, b"only GET and HEAD\n", TYPES["txt"])

    do_POST = do_PUT = do_DELETE = do_PATCH = do_OPTIONS = refuse

    def log_message(self, form, *args):
        if self.server.verbose:
            super().log_message(form, *args)


def server(folder, port, verbose=False):
    """A server object, for this script and for site/checks/."""
    root = Path(folder).resolve()
    if not (root / "index.html").is_file() and (root / "site/index.html").is_file():
        root = root / "site"
    if not (root / "index.html").is_file():
        raise SystemExit(f"preview.py: no index.html in {root}")
    made = ThreadingHTTPServer((HOST, port), Handler)
    made.daemon_threads = True
    made.root, made.verbose = root, verbose
    return made


if __name__ == "__main__":
    options = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    options.add_argument("folder", type=Path)
    options.add_argument("--port", type=int, default=8871)
    options.add_argument("--quiet", action="store_true")
    args = options.parse_args()
    made = server(args.folder, args.port, not args.quiet)
    print(f"http://{HOST}:{made.server_port}{PREFIX}", flush=True)
    try:
        made.serve_forever()
    except KeyboardInterrupt:
        pass
