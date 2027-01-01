"""Run every check against a build, served by tools/preview.py on this computer.

    python3 site/checks/run.py BUILD_FOLDER [--port 8872] [--shots FOLDER] [--no-browser]

BUILD_FOLDER is the folder written by site/build.py (with site/ and MANIFEST.sha256 inside). Needs deno, and Google
Chrome unless --no-browser is given. The browser result is written to BUILD_FOLDER/BROWSER.md, with a
summary at the end of SECURITY.md. A second build, made in a temporary folder with the other value of the switch in
site/config.json, goes through the same checks without the survey of screens; it is served at the first free port
after the next. The browser result includes a report on narrow, wide and touch screens; browser.mjs says which
of its tests make the run fail. Everything started here is stopped here. Exit code 0 when all checks pass. Written by Claude (claude-opus-5-6), 31 December 2026.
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
import badrecords  # noqa: E402
import formulas  # noqa: E402
import preview  # noqa: E402
import routes  # noqa: E402
import switched  # noqa: E402

CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
DENO = ["deno", "run", "--quiet", "--no-config", "--no-lock", "--cached-only", "--no-prompt", "--allow-net=" + preview.HOST]


def browser(base, port, shots, other):
    """Start Chrome with an empty profile, run browser.mjs, stop Chrome. `other` is the address of the second build."""
    with tempfile.TemporaryDirectory(prefix="atlas-chrome-", ignore_cleanup_errors=True) as profile:
        chrome = subprocess.Popen([CHROME, "--headless=new", f"--user-data-dir={profile}", f"--remote-debugging-port={port}",
                                   "--remote-debugging-address=" + preview.HOST, "--no-first-run", "--no-default-browser-check",
                                   "--disable-background-networking", "--disable-component-update", "--disable-sync", "--disable-breakpad", "--disable-crash-reporter",
                                   "--window-size=1440,900", "about:blank"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            run = subprocess.run(DENO + [f"--allow-write={shots}", str(HERE / "browser.mjs"), base, f"http://{preview.HOST}:{port}", str(shots), other],
                                 capture_output=True, text=True, timeout=900)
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


def screens(result):
    """The report on narrow, wide and touch screens, as lines of Markdown."""
    results, tests = result["results"], result["tests"]
    names = list(dict.fromkeys(r["screen"] for r in results))
    lines = ["", "## Narrow, wide and touch screens", "",
             "Every view as a first visit, 900 px high. 360, 414 and 768 are emulated touch screens. `1440-zoom150` has the page zoom at 150 %. "
             "A number counts the views that miss the test; `!` marks a miss that makes the run fail.", "",
             "| test | " + " | ".join(names) + " |", "|---" * (len(names) + 1) + "|"]
    for test, meaning in tests.items():
        cells = []
        for name in names:
            here = [r for r in results if r["test"] == test and r["screen"] == name]
            missed = [r for r in here if not r["good"]]
            cells.append("" if not here else "ok" if not missed else str(len(missed)) + ("!" if any(r["must"] for r in missed) else ""))
        lines.append(f"| {meaning} | " + " | ".join(cells) + " |")
    lines += ["", "What was missed:", ""]
    return lines + [f"- {r['screen']}, {r['view']}, {r['test']}{' (fails the run)' if r['must'] else ''}: {r['text']}" for r in results if not r["good"]]


def main():
    options = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    options.add_argument("build", type=Path)
    options.add_argument("--port", type=int, default=8872, help="Chrome uses the next port, and the second build a free one after that")
    options.add_argument("--shots", type=Path, help="folder for the screenshots (default: a temporary one)")
    options.add_argument("--no-browser", action="store_true")
    args = options.parse_args()
    build = args.build.resolve()
    servers, bases = [], []

    def serve(folder, *ports):
        """Serve a build at the first of these ports that is free. Returns the port."""
        for port in ports:
            try:
                servers.append(preview.server(folder, port))
                break
            except OSError:
                if port == ports[-1]:
                    raise
        threading.Thread(target=servers[-1].serve_forever, daemon=True).start()
        bases.append(f"http://{preview.HOST}:{port}{preview.PREFIX}")
        return port

    def modules(base):
        with tempfile.TemporaryDirectory(prefix="atlas-modules-") as folder:
            folder = str(Path(folder).resolve())
            subprocess.run(DENO + [f"--allow-read={folder}", f"--allow-write={folder}", str(HERE / "atlas.mjs"), base, Path(folder).as_uri()], check=True, timeout=300)
    spare_build = tempfile.TemporaryDirectory(prefix="atlas-switch-")
    try:
        serve(build, args.port)
        print("\n".join(routes.run(args.port, build, switched.is_public())), flush=True)
        print(badrecords.run(), flush=True)
        print(formulas.run(), flush=True)
        modules(bases[0])
        other, state = switched.build_other(Path(spare_build.name).resolve())
        port = serve(other, *range(args.port + 2, args.port + 9))
        print("The same with the switch turned:", *routes.run(port, other, state, ready=False), sep="\n  ", flush=True)
        modules(bases[1])
        subprocess.run([sys.executable, "-I", str(HERE / "laver.py")], check=True, timeout=300)
        if args.no_browser:
            return
        with tempfile.TemporaryDirectory(prefix="atlas-shots-") as spare:
            shots = (args.shots or Path(spare)).resolve()
            shots.mkdir(parents=True, exist_ok=True)
            result = browser(bases[0], args.port + 1, shots, bases[1])
    finally:
        for server in servers:
            server.shutdown()
            server.server_close()
        spare_build.cleanup()
    wrong = result["problems"]
    lines = [f"# The build in a browser", "", "Written by `site/checks/run.py`. Google Chrome, headless, an empty profile, the security headers of the web server.", "",
             f"- {result['loads']} page loads, and {result['addresses']} addresses after `#` visited inside one page",
             f"- policy violations: {sum(p['kind'] == 'policy violation' or 'ContentSecurityPolicy' in p['text'] for p in wrong)}",
             f"- all problems (errors, warnings, violations, failed loads, outside requests, failed checks): {len(wrong)}",
             f"- storage keys seen: {', '.join(result['keys'])}", "", "Addresses requested, all below the site's own folder:", ""]
    lines += [f"- `{r or 'index.html (as the folder address)'}`" for r in result["requests"]]
    if wrong:
        lines += ["", "Problems:", ""] + [f"- {p['where']}: {p['kind']}: {p['text']}" for p in wrong]
    lines += screens(result)
    (build / "BROWSER.md").write_text("\n".join(lines) + "\n")
    safety = build / "SECURITY.md"
    kept = safety.read_text().split("\n## Result in a browser\n")[0].rstrip("\n")
    safety.write_text(kept + "\n\n## Result in a browser\n\n" + "\n".join(lines[4:8]) + "\n- every address requested is listed in `BROWSER.md`\n")
    print(f"Browser: {result['loads']} loads, {result['addresses']} addresses, {len(wrong)} problems, {len(result['pictures'])} screenshots")
    missed = [r for r in result["results"] if not r["good"]]
    print(f"Screens: {len(result['results'])} tests, {len(missed)} missed, {sum(r['must'] for r in missed)} of them fail the run; see {build / 'BROWSER.md'}")
    for p in wrong[:20]:
        print("  ", p["where"], "|", p["kind"], "|", p["text"])
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
