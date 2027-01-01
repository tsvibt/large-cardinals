"""Run every check against a build, served by tools/preview.py on this computer.

    python3 site/checks/run.py BUILD_FOLDER [--port 8872] [--shots FOLDER] [--no-browser]

BUILD_FOLDER is the folder written by site/build.py (with site/ and MANIFEST.sha256 inside). Needs deno, and Google
Chrome unless --no-browser is given. The browser result is written to BUILD_FOLDER/BROWSER.md, with a
summary at the end of SECURITY.md. Everything started here
is stopped here. Exit code 0 when all checks pass. Written by Claude (claude-opus-5-6), 31 December 2026.
"""
import argparse
import json
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "tools")]
import preview  # noqa: E402
import routes  # noqa: E402

CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
DENO = ["deno", "run", "--quiet", "--no-config", "--no-lock", "--cached-only", "--no-prompt", "--allow-net=" + preview.HOST]


def browser(base, port, shots):
    """Start Chrome with an empty profile, run browser.mjs, stop Chrome."""
    with tempfile.TemporaryDirectory(prefix="atlas-chrome-", ignore_cleanup_errors=True) as profile:
        chrome = subprocess.Popen([CHROME, "--headless=new", f"--user-data-dir={profile}", f"--remote-debugging-port={port}",
                                   "--remote-debugging-address=" + preview.HOST, "--no-first-run", "--no-default-browser-check",
                                   "--disable-background-networking", "--disable-component-update", "--disable-sync", "--disable-breakpad", "--disable-crash-reporter",
                                   "--window-size=1440,900", "about:blank"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            run = subprocess.run(DENO + [f"--allow-write={shots}", str(HERE / "browser.mjs"), base, f"http://{preview.HOST}:{port}", str(shots)],
                                 capture_output=True, text=True, timeout=400)
        finally:
            chrome.terminate()
            try:
                chrome.wait(10)
            except subprocess.TimeoutExpired:
                chrome.kill()
                chrome.wait()
    if run.returncode:
        raise SystemExit("browser check did not finish:\n" + run.stderr)
    return json.loads(run.stdout)


def main():
    options = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    options.add_argument("build", type=Path)
    options.add_argument("--port", type=int, default=8872, help="Chrome uses the next port")
    options.add_argument("--shots", type=Path, help="folder for the screenshots (default: a temporary one)")
    options.add_argument("--no-browser", action="store_true")
    args = options.parse_args()
    build = args.build.resolve()
    server = preview.server(build, args.port)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    base = f"http://{preview.HOST}:{args.port}{preview.PREFIX}"
    try:
        print("\n".join(routes.run(args.port, build)), flush=True)
        with tempfile.TemporaryDirectory(prefix="atlas-modules-") as folder:
            folder = str(Path(folder).resolve())
            subprocess.run(DENO + [f"--allow-read={folder}", f"--allow-write={folder}", str(HERE / "atlas.mjs"), base, Path(folder).as_uri()], check=True, timeout=300)
        subprocess.run([sys.executable, "-I", str(HERE / "laver.py")], check=True, timeout=300)
        if args.no_browser:
            return
        with tempfile.TemporaryDirectory(prefix="atlas-shots-") as spare:
            shots = (args.shots or Path(spare)).resolve()
            shots.mkdir(parents=True, exist_ok=True)
            result = browser(base, args.port + 1, shots)
    finally:
        server.shutdown()
        server.server_close()
    wrong = result["problems"]
    lines = [f"# The build in a browser", "", "Written by `site/checks/run.py`. Google Chrome, headless, an empty profile, the security headers of the web server.", "",
             f"- {result['loads']} page loads, and {result['addresses']} addresses after `#` visited inside one page",
             f"- policy violations: {sum(p['kind'] == 'policy violation' or 'ContentSecurityPolicy' in p['text'] for p in wrong)}",
             f"- all problems (errors, warnings, violations, failed loads, outside requests, failed checks): {len(wrong)}",
             f"- storage keys seen: {', '.join(result['keys'])}", "", "Addresses requested, all below the site's own folder:", ""]
    lines += [f"- `{r or 'index.html (as the folder address)'}`" for r in result["requests"]]
    if wrong:
        lines += ["", "Problems:", ""] + [f"- {p['where']}: {p['kind']}: {p['text']}" for p in wrong]
    (build / "BROWSER.md").write_text("\n".join(lines) + "\n")
    safety = build / "SECURITY.md"
    kept = safety.read_text().split("\n## Result in a browser\n")[0].rstrip("\n")
    safety.write_text(kept + "\n\n## Result in a browser\n\n" + "\n".join(lines[4:8]) + "\n- every address requested is listed in `BROWSER.md`\n")
    print(f"Browser: {result['loads']} loads, {result['addresses']} addresses, {len(wrong)} problems, {len(result['pictures'])} screenshots")
    for p in wrong[:20]:
        print("  ", p["where"], "|", p["kind"], "|", p["text"])
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
