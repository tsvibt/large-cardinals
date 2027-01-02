"""The links to the repository on GitHub, and a build with the other value of the switch in site/config.json.

run.py tests both states in every run. The second build is made by build.py from a copy of the repository in a temporary
folder, where only config.json is different. Nothing in the repository is changed, and the copy is never uploaded.
Written by Claude (claude-opus-5-6), 1 January 2027.
"""
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote

REPO = Path(__file__).resolve().parents[2]
REPOSITORY = "https://github.com/tsvibt/large-cardinals"
OWNER = REPOSITORY.rsplit("/", 1)[0] + "/"


def is_public():
    """What site/config.json says."""
    return json.loads((REPO / "site/config.json").read_text())["repo_public"]


def build_other(folder):
    """Build the site with the switch turned. Returns (folder of the build, state of the switch in it)."""
    copy, out, state = folder / "repository", folder / "build", not is_public()
    shutil.copytree(REPO, copy, symlinks=True, ignore=shutil.ignore_patterns(".git", "__pycache__", ".lake"))
    (copy / "site/config.json").write_text(json.dumps({"repo_public": state}) + "\n")
    made = subprocess.run([sys.executable, str(copy / "site/build.py"), "--stamp", "switch-test", "--out", str(out)], capture_output=True, text=True, timeout=300)
    if made.returncode:
        raise AssertionError("the build with the other value of repo_public stops: " + made.stderr[-600:])
    return out, state


def headings(text):
    """The names of the sections of a Markdown file, as GitHub makes them from the headings."""
    text, seen, names = re.sub(r"^(```|~~~).*?^\1", "", text, flags=re.S | re.M), {}, set()
    for line in re.findall(r"^ {0,3}#{1,6}\s+(.+?)\s*#*\s*$", text, re.M):
        line = re.sub(r"\[([^\]]*)\](?:\([^)]*\)|\[[^\]]*\])", r"\1", line)
        line = re.sub(r"(?<!\w)[*_]{1,3}|[*_]{1,3}(?!\w)|`|\*", "", line)
        name = re.sub(r"[^\w\- ]", "", line.lower()).replace(" ", "-")
        seen[name] = seen.get(name, -1) + 1
        names.add(f"{name}-{seen[name]}" if seen[name] else name)
    return names


def git(*words):
    return subprocess.run(["git", "-C", str(REPO), *words], capture_output=True, text=True, timeout=60)


def committed():
    """(names of the files in the commit that is checked out, a function that reads one of them)"""
    listed = git("ls-tree", "-r", "-z", "--name-only", "HEAD")
    if listed.returncode:
        raise AssertionError("git does not list the files of this commit: " + listed.stderr.strip())
    return set(listed.stdout.split("\0")) - {""}, lambda path: git("show", "HEAD:" + path).stdout


def links(served, public, ready=True):
    """Check every address of the repository in the files of a build. Returns a line for the report.

    With `ready`, a build that may be uploaded: each address leads to something in the commit that the site is built
    from, and that commit is in the main branch on GitHub, which the addresses name. Otherwise, a build made only to
    test the switch: the files as they are in this folder, whether or not they are committed."""
    found = [(name, address) for name, body in served.items() if name.endswith((".html", ".json", ".js", ".css", ".svg"))
             for address in re.findall(re.escape(OWNER) + r"[^\s\"'<>\\]*", body.decode())]
    for name, body in served.items():
        for tag in re.findall(r"<a\s[^>]*>", body.decode() if name.endswith(".html") else ""):
            if re.search(r'href="https?:', tag) and 'rel="noopener noreferrer"' not in tag:
                raise AssertionError(f"{name}: an outside link without rel: {tag}")
    marked = b'id="repository"' in served["index.html"], "app/github.svg" in served
    if not public:
        if found or any(marked):
            raise AssertionError(f"{len(found)} links to a repository that is not public, the first in {found[:1]}; mark and its file: {marked}")
        return "switch off: no link to the repository on GitHub, and no mark"
    if marked != (True, True) or ("index.html", REPOSITORY) not in found:
        raise AssertionError("the mark beside the title is missing")
    if ready:
        files, read = committed()
        if git("merge-base", "--is-ancestor", "HEAD", "origin/main").returncode:
            raise AssertionError("the links name the main branch on GitHub, and this commit is not in origin/main")
    else:
        files = {str(p.relative_to(REPO)) for part in REPO.iterdir() if part.name != ".git" for p in (part.rglob("*") if part.is_dir() else [part]) if p.is_file()}

        def read(path):
            return (REPO / path).read_text(encoding="utf-8")
    folders = {path.rsplit("/", n)[0] for path in files for n in range(1, path.count("/") + 1)}
    kept = {}
    for name, address in sorted(set(found)):
        if address == REPOSITORY:
            continue
        parts = re.fullmatch(re.escape(REPOSITORY) + r"/(blob|tree)/main/([^#?]+)(?:#(.+))?", address)
        path = parts and unquote(parts[2])
        if not parts or path not in (files if parts[1] == "blob" else folders):
            raise AssertionError(f"{name}: {address} leads to nothing in the repository")
        section = parts[3] and unquote(parts[3])
        if not section:
            continue
        text = kept.setdefault(path, read(path))
        line = re.fullmatch(r"L(\d+)", section)
        if not (0 < int(line[1]) <= len(text.splitlines()) if line else section in headings(text)):
            raise AssertionError(f"{name}: {address}: no such line or section")
    # What the panels promise: a page for each principle that has one, and the line of each theorem.
    pages = theorems = 0
    for name in (n for n in served if n.startswith("data/principles/")):
        panel = json.loads(served[name])
        if panel["page"]:
            pages += 1
            if panel["page"].get("href") != f"{REPOSITORY}/blob/main/{panel['page']['path']}":
                raise AssertionError(f"{name}: no link to the page of the principle")
        for bound in panel["bounds"]:
            if bound["checked"] != "Lean-checked":
                continue
            theorems += 1
            path, _, line = bound["lean"].get("href", "").removeprefix(REPOSITORY + "/blob/main/").partition("#L")
            if path != bound["lean"]["file"] or not line or bound["lean"]["name"].split(".")[-1] not in kept[path].splitlines()[int(line) - 1]:
                raise AssertionError(f"{name}: no link to the line of {bound['lean']['name']}")
        for x in (panel["lean"] or {"theorems": []})["theorems"]:
            theorems += 1
            path, _, line = x.get("href", "").removeprefix(REPOSITORY + "/blob/main/").partition("#L")
            if path != x["file"] or not line or x["name"].split(".")[-1] not in kept[path].splitlines()[int(line) - 1]:
                raise AssertionError(f"{name}: no link to the line of {x['name']}")
        for other in panel["related"]:
            if other["how"] == "Lean-checked" and not other.get("lean"):
                raise AssertionError(f"{name}: no Lean file for the relation to {other['code']}")
    if not pages or not theorems or json.loads(served["data/site.json"])["leanFiles"] != REPOSITORY + "/tree/main/lean":
        raise AssertionError("links to the pages of principles, to theorems or to the Lean packages are missing")
    return (f"switch on: {len(found)} links to the repository on GitHub, {len(set(a for _, a in found))} different ones, each to a file, folder, line or section that is there; "
            f"{pages} pages of principles and {theorems} theorems")
