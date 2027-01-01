"""Build the static atlas. Standard library only (the markdown module is needed once reading pages exist).

    python3 site/build.py --stamp 2026-12-31a [--out FOLDER]

Writes FOLDER/site/ (the files to upload), FOLDER/MANIFEST.sha256 and FOLDER/SECURITY.md. Without --out the folder is
deploy/builds/<stamp>/ beside the repository. The same inputs and stamp give the same bytes. The build stops with a
message when the data is inconsistent or when a file breaks one of the rules in site/README.md.

Written by Claude (claude-opus-5-6), 31 December 2026. It replaces the local server of the first version of the atlas.
"""
import argparse
import calendar
import hashlib
import html
import json
import posixpath
import re
import shutil
import sys
import unicodedata
from html.parser import HTMLParser
from pathlib import Path
from types import SimpleNamespace
from urllib.parse import unquote, urlsplit

SITE = Path(__file__).resolve().parent
REPO = SITE.parent
sys.path[:0] = [str(SITE), str(REPO / "tools")]
sys.dont_write_bytecode = True
import check  # noqa: E402
import latex  # noqa: E402
import records  # noqa: E402

GITHUB = "https://github.com/tsvibt/large-cardinals/"
TYPES = set("html css js mjs json svg png jpg webp woff2 txt md pdf ico".split())
NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*\Z")      # what the web server accepts, for files and folders
SOURCE_ID = re.compile(r"[A-Za-z0-9]+\Z")


def stop(message):
    raise SystemExit("build.py: " + message)


def read(path):
    if path.is_symlink() or not path.is_file():
        stop(f"not a regular file: {path}")
    return path.read_text(encoding="utf-8")


def read_json(path):
    try:
        return json.loads(read(path))
    except json.JSONDecodeError as error:
        stop(f"{path.name}: {error}")


def dump(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")) + "\n"


def repo_file(name):
    """A file of this repository named by a relative path, or None."""
    parts = Path(name).parts
    if name.startswith("/") or ".." in parts or ".git" in parts:
        stop(f"path leaves the repository: {name}")
    path = REPO / name
    return path if path.is_file() and not path.is_symlink() and REPO in path.resolve().parents else None


HEADER = re.compile(r"Provenance\. Imported (?P<copied>\d{4}-\d\d-\d\d)\. Source: .+?\. Written (?P<day>\d{4}-\d\d-\d\d) by (?P<writer>.+?)\. "
                    r"Status: (?P<status>.+?)\. Changes at import: (?P<changes>.+?)\. Not peer reviewed\.\s*(?:Report: (?P<report>.+?)\s*)?\Z", re.S)


def provenance(path, head):
    """What the opening paragraph of a file says, in parts. The pages of the site show them in words of their own, without
    the branch and the path in the other repository."""
    said = HEADER.match(re.sub(r"^> ?|\*\*", "", head, flags=re.M))
    if not said:
        stop(f"{path}: the provenance paragraph is not in the form of the others")
    return said


def origin(path, text):
    """Branch, commit and path of the original, from the provenance paragraph that opens every imported note."""
    first = text.split("\n\n", 1)[0]
    if not first.startswith("> **Provenance.**"):
        stop(f"{path}: the file does not open with its provenance paragraph")
    found = re.search(r"\bbranch cardinals/([\w.-]+), commit ([0-9a-f]{12,40}), path (\S+) in ", first)
    return dict(zip(("branch", "commit", "path"), found.groups())) if found else None


# ---- content ---------------------------------------------------------------------------------------------------------

def load_sources():
    """data/sources.json joined with data/source-map.json: what the page knows, and the text of each source by its id.

    The text is the copy named by public_path, whole and unchanged, with its provenance paragraph. An entry with a text
    has the address of its typeset page. It gets "copy" when that copy was made from another commit than the one the
    atlas entry was written from.
    """
    sources, where = read_json(SITE / "data/sources.json"), read_json(SITE / "data/source-map.json")
    if set(sources) != set(where):
        stop("sources.json and source-map.json list different ids: " + ", ".join(sorted(set(sources) ^ set(where))))
    public, texts = {}, {}
    for key, source in sources.items():
        if not SOURCE_ID.match(key):
            stop(f"source id {key!r}: letters and digits only")
        for later in source.get("later", []):
            if later not in sources:
                stop(f"source {key}: unknown later source {later}")
        has_note = source.get("note", True)
        path = where[key].get("public_path")
        entry = dict(source, note=has_note)
        entry.pop("copy", None)
        if path is not None:
            file = repo_file(path)
            if not file:
                stop(f"source {key}: {path} is not a file of this repository")
            if has_note:
                texts[key] = read(file)
                made_from = origin(path, texts[key])
                pin = {k: source.get(k, "") for k in ("branch", "commit", "path")}
                if made_from and not (made_from["branch"] == pin["branch"] and made_from["path"] == pin["path"] and pin["commit"].startswith(made_from["commit"])):
                    entry["copy"] = made_from
                entry["page"] = f"note/{key}.html"
        public[key] = entry
    return public, texts


# ---- news and search -------------------------------------------------------------------------------------------------

def with_formulas(text):
    """A plain text with LaTeX in it, as the nested lists that app/record.js turns into elements. None without a formula."""
    parts, at = [], 0
    for found in latex.FORMULA.finditer(text):
        tex, block = latex.parts(found)
        try:
            made = latex.mathml(tex, block)
        except latex.Unsupported as error:
            stop(f"news.js: the formula {tex.strip()[:60]}: {error}")
        tree = records.Tree()
        tree.feed(f'<span class="formula">{made}</span>' if block else made)
        parts += [text[at:found.start()], *tree.root]
        at = found.end()
    return records.close_up([part for part in [*parts, text[at:]] if part]) if parts else None


def news():
    """(addresses, texts). The address of each item of data/news.js, in the order of the file, is its day and the first six
    words of its title. The texts are those with formulas, typeset, by address."""
    text = read(SITE / "data/news.js")
    found = re.search(r"^export const findings = (\[.*\]);\s*\Z", text, re.S | re.M)
    if not found:
        stop("news.js: the list of findings was not found")
    plain = re.sub(r'("(?:[^"\\]|\\.)*")|,(?=\s*\])', lambda m: m[1] or "", found[1])  # JSON has no comma before a closing bracket
    try:
        items = json.loads(plain)
    except json.JSONDecodeError as error:
        stop(f"news.js: {error}")
    slugs, texts = [], {}
    for day, _, title, summary, *_ in items:
        if latex.FORMULA.search(title):
            stop(f"news.js: a formula in the title {title}. Titles are plain text")
        words = re.findall(r"[a-z0-9]+", unicodedata.normalize("NFKD", title).encode("ascii", "ignore").decode().lower())
        slug = "-".join([day, *words[:6]])
        if slug in slugs or not words:
            stop(f"news.js: two items with the address {slug}. Change the first words of one title")
        slugs.append(slug)
        if made := with_formulas(summary):
            texts[slug] = made
    return slugs, texts


def defined_terms():
    """The words that the checked records define, by the code of the principle. The search finds a principle by them."""
    made = [read_json(path) for path in sorted((SITE / "data/principles").glob("*.json"))]
    words = {r["code"]: [latex.FORMULA.sub(" ", t["term"]).strip(" -,") for t in r["defined_terms"]] for r in made}  # without formulas
    return {code: list(filter(None, terms)) for code, terms in words.items()}


# ---- reading pages ---------------------------------------------------------------------------------------------------

class Checked(HTMLParser):
    """Refuses everything in a rendered page that is not plain text markup."""
    TAGS = set("""article h1 h2 h3 h4 h5 h6 p a strong em code pre ul ol li table thead tbody tr th td blockquote hr br sup sub
        span details summary div math semantics annotation mrow mi mo mn mtext msub msup msubsup mfrac mspace msqrt mover mtable mtr mtd
        mroot munder munderover mstyle mphantom""".split())
    ATTRS = set("""href id class display encoding mathvariant stretchy width linethickness start rel form lspace rspace minsize maxsize
        scriptlevel displaystyle""".split())

    def __init__(self, name):
        super().__init__()
        self.name, self.ids, self.links = name, set(), []

    def handle_starttag(self, tag, attrs):
        if tag not in self.TAGS:
            stop(f"reading page {self.name}: tag <{tag}>")
        for key, value in attrs:
            if key not in self.ATTRS:
                stop(f"reading page {self.name}: attribute {key} on <{tag}>")
            if key == "id":
                if value in self.ids:
                    stop(f"reading page {self.name}: two sections with the id {value}")
                self.ids.add(value)
            if key == "href":
                self.links.append(value)


def shell(title, nav, article):
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<script src="../app/zoom.js"></script>
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{html.escape(title)} · Large cardinal atlas</title>
<link rel="icon" href="../app/mark.svg">
<link rel="stylesheet" href="../app/math.css">
<link rel="stylesheet" href="../app/reading.css"></head>
<body>{nav}
{article}</body></html>
"""


def same_section(a, b):
    """GitHub and the markdown module make section names a little differently: accents, symbols, doubled dashes."""
    def plain(name):
        name = unicodedata.normalize("NFKD", unquote(name)).encode("ascii", "ignore").decode().lower()
        return re.sub(r"[^a-z0-9]+", "-", name).strip("-")
    return plain(a) == plain(b)


def github(path, kind="blob"):
    """The address of a file (or with kind="tree" a folder) of this repository on GitHub, or None while the repository is not public."""
    return f"{GITHUB}{kind}/main/{path}" if repo_public() else None


def typeset(slug, source, text, near):
    """Markdown with LaTeX (the delimiters are those of latex.FORMULA) as an <article>. Raw HTML in the source is shown as text.

    `source` is the path of the Markdown file, `near(path)` the address of the page made from a file of this repository,
    or None. A file without such a page is linked on GitHub, or named without a link while the repository is not
    public. Returns (article, what Checked saw, formulas that stay TeX source, the files named without a link)."""
    import markdown
    from markdown.extensions.tables import TableExtension
    from markdown.extensions.toc import TocExtension
    stash, unknown, unlinked = [], [], []

    def keep(fragment):
        stash.append(fragment)
        return f"\ue000{len(stash) - 1}\ue001"  # private-use characters: the markdown module has its own use for control characters

    def math(match):
        tex, block = latex.parts(match)
        try:
            made = latex.mathml(tex, block)
            kind = "formula numbered" if 'class="tag"' in made else "formula"
            return keep(f'<span class="{kind}">{made}</span>' if block else made)
        except latex.Unsupported as error:
            unknown.append(f"{error} in {' '.join(tex.split())[:70]}")
            return keep('<code class="tex">' + html.escape(tex.strip()) + "</code>")

    # Code is set aside first, so that a dollar sign in it is left alone.
    pieces = re.split(r"(^```.*?^```[^\n]*$|`[^`\n]+`)", text, flags=re.S | re.M)
    pieces[::2] = [latex.FORMULA.sub(math, part) for part in pieces[::2]]
    tool = markdown.Markdown(extensions=["fenced_code", "sane_lists", TableExtension(use_align_attribute=True), TocExtension(permalink="¶", permalink_class="hlink", permalink_title="")],
                             output_format="html")
    tool.preprocessors.deregister("html_block")
    tool.inlinePatterns.deregister("html")
    body = tool.convert("".join(pieces))
    body = re.sub(r'<(t[hd]) align="(left|center|right)">', r'<\1 class="\2">', body)  # the policy allows no style attributes

    # The one piece of HTML that is kept: a part that opens on a click.
    body = re.sub(r"<p>&lt;details&gt;\s*&lt;summary&gt;([^<]*?)&lt;/summary&gt;</p>", r"<details><summary>\1</summary>", body)
    body = body.replace("<p>&lt;/details&gt;</p>", "</details>")
    if body.count("<details>") != body.count("</details>"):
        stop(f"reading page {slug}: an unfinished <details>")

    def target(match):
        address, label = html.unescape(match[1]), match[2]
        parts = urlsplit(address)
        if parts.scheme == "https":
            if address.startswith(GITHUB.rstrip("/")) and not repo_public():
                unlinked.append(address)
                return label
            return f'<a href="{html.escape(address)}" rel="noopener noreferrer">{label}</a>'
        if not parts.scheme and not parts.netloc:
            anchor = "#" + parts.fragment if parts.fragment else ""
            if not parts.path:
                return f'<a href="{html.escape(anchor)}">{label}</a>'
            inside = posixpath.normpath(posixpath.join(posixpath.dirname(source), parts.path))
            page = near(inside)
            if page:
                return f'<a href="{page}{html.escape(anchor)}">{label}</a>'
            if not inside.startswith("..") and repo_file(inside):
                there = github(inside + anchor)
                if there:
                    return f'<a href="{html.escape(there)}" rel="noopener noreferrer">{label}</a>'
                unlinked.append(inside)
        return label
    body = body.replace(chr(92) + "$", "$")  # an escaped dollar sign
    body = re.sub(r'<a href="([^"]*)"(?: title="[^"]*")?>(.*?)</a>', target, body, flags=re.S)
    body = re.sub(r'<a class="hlink" href="(#[^"]*)" title="">', r'<a class="hlink" href="\1">', body)
    # The page title needs no anchor of its own: the page's address is its anchor.
    body = re.sub(r'<h1 id="[^"]*">(.*?)<a class="hlink" href="#[^"]*">¶</a></h1>', r'<h1>\1</h1>', body, flags=re.S)
    if [int(n) for n in re.findall("\ue000(\\d+)\ue001", body)] != list(range(len(stash))):
        stop(f"reading page {slug}: a formula was lost on the way")
    body = re.sub("\ue000(\\d+)\ue001", lambda m: stash[int(m[1])], body)
    article = f"<article>{body}</article>"
    seen = Checked(slug)
    seen.feed(article)
    return article, seen, unknown, unlinked


# At the foot of a page that names such files.
UNLINKED = "Some files that this text names are not pages of this site, and stand here without a link."


def render(slug, page, text, near, present):
    """One of the reading pages under review/."""
    head, body = text.split("\n\n", 1)
    article, seen, unknown, unlinked = typeset(slug, page["source"], body, near)
    said = provenance(page["source"], head)
    under, foot = standing(page["source"], said, body, near, "", bool(unlinked))
    article = framed(slug, article, under, foot)
    title = re.search(r"^# (.+)$", text, re.M)
    scope = "review/review" if page["scope"] == "review" else "all/all"
    nav = "".join(f'\n<a href="{s}.html">{html.escape(t)}</a>' for s, t in
                  [("finitary-search", "Review"), ("finite-stars", "Star argument"), ("citation-index", "Citation index")] if s in present)
    nav = (f"""<nav><a href="../#{page['view']}/{page['entry']}/-/down/plg/-/dra/{scope}">← Atlas · {page['entry']}</a>{nav}"""
           f"<span>{html.escape(page['date'])}</span></nav>")
    return shell(title[1] if title else slug, nav, article), seen, unknown


def long_date(day):
    year, month, number = day.split("-")
    return f"{int(number)} {calendar.month_name[int(month)]} {year}"


def standing(path, said, text, near, version, unlinked):
    """The line under the title of a page, and the lines at its foot: who wrote the text, its status, where the copy is.

    The status of some texts is long and has links, so the foot has it in full and the line under the title leads there."""
    day, status, report = long_date(said["day"]), " ".join(said["status"].split()), said["report"]
    word = next((w for w in ("draft", "Lean-checked", "checked by a second reader", "open", "refuted", "retracted") if status.startswith(w)), None)
    if not word:
        stop(f"{path}: the status {status[:40]!r} does not begin with a status word")
    parts = "except for" in status
    plain = not parts and len(status) < 80 and "[" not in status
    first = f"AI-written draft, {day}, not peer reviewed." if word == "draft" else f"AI-written, {day}, not peer reviewed. Status: {status if plain else word}."
    under = f'<p class="status">{html.escape(first)}'
    if not plain or report:
        under += ' <a href="#about-this-text">' + ("Some claims have another status: see the end of the page" if parts else "More about the status at the end of the page") + "</a>."
        # The links in the status are written like those of the text, some of them with an address from its list of links.
        lists = re.findall(r"^\[[^\]]+\]: .*$", text, re.M)
        words = f"Status: {status}." + (f" Report: {' '.join(report.split())}" if report else "")
        made, *_ = typeset(path, path, "\n".join([words, "", *lists]), near)
        full = made.removeprefix("<article>").removesuffix("</article>").strip().replace("<p>", '<p class="standing">')
    else:
        full = ""
    small = f"Written by {said['writer']}. Copied into the project's repository on {long_date(said['copied'])}. Changes made to the copy: {' '.join(said['changes'].split())}.{version}"
    if unlinked:
        small += " " + UNLINKED
    there = github(path)
    place = f'<a href="{html.escape(there)}" rel="noopener noreferrer">This text on GitHub</a>' if there else f"In the repository: {html.escape(path)}"
    return under + "</p>", f'<div id="about-this-text">{full}<p class="provenance">{html.escape(small)} {place}</p></div>'


def framed(name, article, under, foot):
    """An article with a line under its title and lines at its foot."""
    article, count = re.subn(r"</h1>", lambda m: m[0] + under, article, count=1)
    if not count:
        stop(f"{name}: the text has no title")
    return article.removesuffix("</article>") + foot + "</article>"


def note(key, where, sources, text, near):
    """The page of one source note. Its status stands under the title, its provenance in plain words at the foot."""
    source = sources[key]
    head, text = text.split("\n\n", 1)
    article, seen, unknown, unlinked = typeset(key, where["public_path"], text, near)
    said, status = provenance(where["public_path"], head), where["status"]
    if not said["status"].startswith(status):
        stop(f"source {key}: the status is {status!r} in source-map.json and {said['status']!r} in the file")
    version = " The entry of the atlas was written from another version of this text." if "copy" in source else ""
    under, foot = standing(where["public_path"], said, text, near, version, bool(unlinked))
    if source.get("later"):
        under += '<p class="later">Later results: ' + ", ".join(f'<a href="../{sources[k]["page"]}">{html.escape(sources[k]["title"])}</a>' for k in source["later"]) + "</p>"
    article = framed(f"source {key}", article, under, foot)
    entry = where.get("entry")
    at = "/" + entry if entry else ""
    nav = ('<nav><a class="home" href="../">Large cardinals</a>'
           f'<a href="../#map{at}">Strength</a><a href="../#list{at}">List</a><a href="../#literature">Literature</a><a href="../#implications">Implications</a><a href="../#origins{at}">Origins</a>'
           + (f'<a class="entry" href="../#map/{entry}/-/down/plg/-/dra/all">Entry {html.escape(entry)}</a>' if entry else "") + "</nav>")
    return shell(source["title"], nav, article), seen, unknown


def all_pages(extra, sources, notes):
    """Every typeset page: (reading pages by slug, notes by source id)."""
    where = read_json(SITE / "data/source-map.json")
    catalog = read(SITE / "data/catalog.js") + read(SITE / "data/literature.js")
    for key, row in where.items():
        if row.get("entry") and f'"{row["entry"]}"' not in catalog:
            stop(f"source-map.json: {key}: no entry {row['entry']} in the atlas")
    pages, texts = read_json(SITE / "data/pages.json"), {}
    for slug, page in pages.items():
        path = extra / Path(page["source"]).name if extra else repo_file(page["source"])
        if path and path.is_file():
            texts[slug] = read(path)
            origin(page["source"], texts[slug])
    made = {pages[slug]["source"]: f"review/{slug}.html" for slug in texts}
    made |= {where[key]["public_path"]: source["page"] for key, source in sources.items() if "page" in source}

    def near(path):
        return "../" + made[path] if path in made else None
    out, found = {}, {}
    for slug, text in texts.items():
        name = f"review/{slug}.html"
        out[name], found[name], unknown = render(slug, pages[slug], text, near, texts)
        report(slug, unknown)
    for key, source in sources.items():
        if "page" in source:
            name = source["page"]
            out[name], found[name], unknown = note(key, where[key], sources, notes[key], near)
            report(key, unknown)
    for name, page in found.items():
        for link in set(page.links):
            parts = urlsplit(link)
            if parts.scheme or not parts.fragment:
                continue
            goal = posixpath.normpath(posixpath.join(posixpath.dirname(name), parts.path)) if parts.path else name
            ids = found[goal].ids
            if parts.fragment not in ids:
                fits = [i for i in ids if same_section(i, parts.fragment)]
                if len(fits) != 1:
                    stop(f"{name}: no section {link}")
                out[name] = out[name].replace(f'href="{html.escape(link)}"', f'href="{html.escape(parts.path)}#{fits[0]}"')
    seen = {slug: found[f"review/{slug}.html"] for slug in texts}
    for slug, anchor in re.findall(r'"review/([a-z-]+)\.html(?:#([^"]+))?"', read(SITE / "data/catalog.js")):
        if slug not in pages:
            stop(f"catalog.js: reading page {slug} is not in pages.json")
        if slug in seen and anchor and anchor not in seen[slug].ids:
            stop(f"catalog.js: {slug} has no section #{anchor}")
    return out, list(texts)


def report(name, unknown):
    if unknown:
        print(f"note: {name}: {len(unknown)} formulas shown as TeX source: " + "; ".join(sorted(set(unknown))))


# ---- records of the principles ---------------------------------------------------------------------------------------

def repo_public():
    """Whether the pages may link to the repository on GitHub. config.json says so, and nothing else does."""
    value = read_json(SITE / "config.json").get("repo_public")
    if not isinstance(value, bool):
        stop("config.json: repo_public is true or false")
    return value


def load_records(sources, made, folder=SITE / "data/principles"):
    """The panels of the principles: (index for site.json, files). `made` has the typeset pages by name."""
    catalog, literature, hierarchy = (read(SITE / f"data/{name}.js") for name in ("catalog", "literature", "hierarchy"))
    landmarks = catalog[:catalog.index("function principle(")] + hierarchy
    where = {row["public_path"]: key for key, row in read_json(SITE / "data/source-map.json").items() if row.get("public_path")}
    pages = {path: sources[key]["page"] for path, key in where.items() if "page" in sources[key]}
    pages |= {page["source"]: f"review/{slug}.html" for slug, page in read_json(SITE / "data/pages.json").items() if f"review/{slug}.html" in made}
    index = re.findall(r"^\| \[([^\]]+)\]\(([a-z0-9-]+\.md)\)", read(REPO / "definitions/README.md"), re.M)

    def row_of(path):
        for name, page in index:
            if path == "definitions/" + page:
                found = re.search(r'"(\w+)",\s*"' + re.escape(name) + '"', landmarks)
                if found:
                    return found[1]

    def section(page, heading):
        ids = re.findall(r'\bid="([^"]+)"', made[page])
        fits = [heading] if heading in ids else [i for i in ids if heading and same_section(i, heading)]
        return f"{page}#{fits[0]}" if len(fits) == 1 else page
    tools = SimpleNamespace(
        stop=stop, read=read, typeset=typeset, repo_file=repo_file, near=pages.get, row_of=row_of, section=section,
        row=lambda name: f'"{name}"' in landmarks, references=set(re.findall(r"^  (\w+): \[", catalog + literature + hierarchy, re.M)),
        listed=lambda code, kind: f'"{code}"' in (catalog if kind == "ours" else literature),
        label=lambda path: sources[where[path]]["label"] if path in where else None, github=GITHUB if repo_public() else None,
        private=lambda text: check.LOCAL_PATH.search(text) or check.OTHER_REPO.search(text) or check.CREDENTIAL.search(text) or any(check.emails(text)))
    return records.load(folder, tools)


def principle_codes():
    """The code of every principle, from the two files that draw the map."""
    return (re.findall(r'^ +(?:principle|team)\(\s*"([^"]+)"', read(SITE / "data/catalog.js"), re.M)
            + re.findall(r'^(?:entry\(\s*(?:"[^"]*"|\w+),|checkText\()\s*"([^"]+)"', read(SITE / "data/literature.js"), re.M))


# ---- what is checked before anything is written out ------------------------------------------------------------------

FORBIDDEN = {
    "eval": r"\beval\s*\(", "new Function": r"\bFunction\s*\(", "HTML from text": r"\b(?:innerHTML|outerHTML|insertAdjacentHTML|srcdoc)\b|document\.write",
    "style attribute": r"setAttribute\(\s*[\"']style|cssText", "timer from text": r"set(?:Timeout|Interval)\(\s*[\"'`]",
    "service worker": r"serviceWorker", "cookie": r"\bcookie\b", "other storage": r"sessionStorage|indexedDB|\bcaches\b",
    "other requests": r"XMLHttpRequest|WebSocket|EventSource|sendBeacon|\bWorker\s*\(|importScripts|RTCPeer", "dynamic import": r"\bimport\s*\(",
    "window messages": r"postMessage|window\.open|\bopener\b",
}


class Page(HTMLParser):
    def __init__(self, name):
        super().__init__()
        self.name, self.loads, self.links, self.problems, self.script = name, [], [], [], False

    def handle_starttag(self, tag, attrs):
        given = dict(attrs)
        self.script = tag == "script"
        bad = [k for k in given if k.startswith("on") or k in ("style", "srcdoc", "action", "formaction", "ping")]
        if bad or tag in ("style", "base", "iframe", "object", "embed", "form", "frame") or "http-equiv" in given:
            self.problems.append(f"{self.name}: <{tag} {' '.join(bad)}>")
        if tag == "script" and not given.get("src"):
            self.problems.append(f"{self.name}: inline script")
        for key in ("src", "href", "srcset", "data", "poster"):
            if key in given and (tag != "a"):
                self.loads.append(given[key])
        if tag == "a" and given.get("href"):
            self.links.append(given["href"])

    def handle_data(self, data):
        if self.script and data.strip():
            self.problems.append(f"{self.name}: inline script")

    def handle_endtag(self, tag):
        self.script = False


def inspect(files):
    """Check the finished files. Returns (problems, facts for SECURITY.md)."""
    problems, loads, fetches, imports, storage, hosts = [], [], [], [], [], {}
    for name, body in files.items():
        kind = name.rsplit(".", 1)[-1]
        if kind not in TYPES or not all(NAME.match(part) for part in name.split("/")):
            problems.append(f"{name}: type or name not served")
        if any(other.startswith(name + "/") for other in files):
            problems.append(f"{name}: a file and a folder with one name")
        if len(body) == 0:
            problems.append(f"{name}: empty file")
        if kind in ("png", "jpg", "webp", "woff2", "pdf", "ico"):
            continue
        text = body.decode("utf-8")

        def inside(address):
            parts = urlsplit(address)
            path = posixpath.normpath(posixpath.join(posixpath.dirname(name), parts.path))
            if parts.scheme or parts.netloc or address.startswith("/") or path not in files:
                problems.append(f"{name}: loads {address}")
            return path
        if kind == "html":
            page = Page(name)
            page.feed(text)
            problems += page.problems
            loads += [f"{name} loads {inside(a)}" for a in page.loads]
            for address in page.links:
                parts = urlsplit(address)
                if parts.scheme == "https" or not parts.scheme and not parts.netloc and not parts.path:
                    continue
                goal = posixpath.normpath(posixpath.join(posixpath.dirname(name), parts.path)) if not parts.scheme and not parts.netloc else ""
                # The server answers a folder address only with a slash at its end, and only when the folder has an index.html.
                if parts.path.endswith("/"):
                    goal = posixpath.normpath(goal + "/index.html")
                if not goal or address.startswith("/") or goal not in files:
                    problems.append(f"{name}: links to {address}")
        if kind == "svg" and re.search(r"<script|\son\w+=|javascript:|<foreignObject|href=", text, re.I):
            problems.append(f"{name}: active content in an image")
        if kind == "css":
            if re.search(r"url\(|@import|@font-face|expression\(", text, re.I):
                problems.append(f"{name}: a style sheet loads something")
        if kind in ("js", "mjs"):
            for rule, pattern in FORBIDDEN.items():
                problems += [f"{name}: {rule}: {m[0]}" for m in re.finditer(pattern, text)]
            imports += [f"{name} imports {inside(a)}" for a in re.findall(r'^(?:import|export)\b[^;]*?\bfrom\s+"([^"]+)"', text, re.M)]
            for m in re.finditer(r"\bfetch\s*\(.*", text):
                fetches.append(f"{name}: `{m[0].strip()}`")
                if not m[0].startswith("fetch(data("):
                    problems.append(f"{name}: request not built by data(): {m[0]}")
            storage += [f"{name}: `{line.strip()}`" for line in text.splitlines() if "localStorage" in line]
            if "localStorage" in text and '"cardinals:' not in text:
                problems.append(f"{name}: storage key without the prefix cardinals:")
        if check.LOCAL_PATH.search(text) or check.OTHER_REPO.search(text) or check.CREDENTIAL.search(text) or any(check.emails(text)):
            problems.append(f"{name}: private address")
        for host in re.findall(r"https?://([A-Za-z0-9.-]+)", text):
            hosts[host] = hosts.get(host, 0) + 1
        if re.search(r"\bhttp://(?!www\.w3\.org/)", text) and kind in ("js", "html"):
            problems.append(f"{name}: plain http address")
        if not repo_public() and GITHUB.rstrip("/").encode() in body:
            problems.append(f"{name}: an address of the repository on GitHub, which is not public")
    return problems, dict(loads=loads, fetches=fetches, imports=imports, storage=storage, hosts=hosts)


def security(stamp, files, facts, sources, pages):
    kinds = {}
    for name, body in files.items():
        kind = name.rsplit(".", 1)[-1]
        count, size = kinds.get(kind, (0, 0))
        kinds[kind] = (count + 1, size + len(body))
    first = [n for n in files if n == "index.html" or n.startswith("app/") and not n.endswith("reading.css") or n.startswith("data/") and "/principles/" not in n]
    lines = [f"# What was checked in build {stamp}", "",
             "Written by `site/build.py`. The build fails when one of these checks fails, so this file is a list of passed checks.",
             "Loading the pages in a browser is a separate check, made by `site/checks/run.py`. It adds its result at the end of this file, and the full list to `BROWSER.md`. Without that section the check was not run on this build.", "",
             "## Files", "", f"{len(files)} files, {sum(map(len, files.values())):,} bytes. First visit loads at most {sum(len(files[n]) for n in first):,} bytes before compression.", "",
             "| type | files | bytes |", "|---|---|---|"]
    lines += [f"| {k} | {n} | {size:,} |" for k, (n, size) in sorted(kinds.items())]
    lines += ["", "What one page loads, in bytes before compression:", "", "| page | bytes |", "|---|---|",
              f"| index.html, with its scripts, styles and data | {sum(len(files[n]) for n in first):,} |",
              f"| the record of a principle, when it is chosen | {min(len(b) for n, b in files.items() if '/principles/' in n):,} to {max(len(b) for n, b in files.items() if '/principles/' in n):,} |"]
    lines += [f"| {n}, with zoom.js, math.css, reading.css and mark.svg | {len(b) + sum(len(files[x]) for x in ('app/zoom.js', 'app/math.css', 'app/reading.css', 'app/mark.svg')):,} |" for n, b in files.items() if n.startswith("review/")]
    notes = [len(b) for n, b in files.items() if n.startswith("note/")]
    if notes:
        lines.append(f"| one of the {len(notes)} pages in note/, with the same four files | {min(notes) + sum(len(files[x]) for x in ('app/zoom.js', 'app/math.css', 'app/reading.css', 'app/mark.svg')):,} to {max(notes) + sum(len(files[x]) for x in ('app/zoom.js', 'app/math.css', 'app/reading.css', 'app/mark.svg')):,} |")
    lines += ["", "No other type is present. Every file and folder name starts with a letter or digit and uses only letters, digits, dot, underscore and dash. No link between the files goes to a folder without an `index.html`.",
              "", "## Every address the pages and scripts can request", "",
              "Loaded by the HTML pages (all relative, all present in the build):", ""] + [f"- {x}" for x in facts["loads"]]
    lines += ["", "Imported by the scripts:", ""] + [f"- {x}" for x in facts["imports"]]
    lines += ["", "Requested by the scripts, in full:", ""] + [f"- {x}" for x in facts["fetches"]]
    lines += ["", '`data(name)` is `new URL("../data/" + name, import.meta.url)`, so the requests are `data/site.json` and `data/principles/<file>.json` for the files named there. '
              "The names come from that file, never from the address bar.",
              "", "## Searches with no result", "",
              "Inline scripts, event handler attributes, `style` attributes, `<style>`, `<base>`, frames, forms, `http-equiv`, active content in SVG, `url(` or `@import` in style sheets."]
    lines += ["", "In the scripts:", ""] + [f"- {rule}: `{pattern}`" for rule, pattern in FORBIDDEN.items()]
    lines += ["", "## Storage", "", "Local storage only, no cookies. Every key starts with `cardinals:` and no other key is read. The places:", ""] + [f"- {x}" for x in facts["storage"]]
    lines += ["", "Keys kept: `cardinals:layers`, `cardinals:families`, `cardinals:arrows`, `cardinals:order`, `cardinals:listOrder`, `cardinals:rail`, `cardinals:newsTab`, `cardinals:panelWidths`, "
              "`cardinals:panelWidthsWithNews`, `cardinals:selectionWidths`, `cardinals:differences` (display choices) and `cardinals:zoom:<page path>` (zoom level in percent).",
              "", "## Other hosts named in the files", "",
              "Nothing is loaded from them. They occur as links that the visitor can click, opened with `rel=\"noopener noreferrer\"`, as text in the notes, or as the SVG namespace name.", ""]
    lines += [f"- {host} ({n})" for host, n in sorted(facts["hosts"].items())]
    lines += ["", "## Code from outside", "", "None in these files. KaTeX 0.19.1 (MIT license) typesets the formulas on the computer that makes the build, without access to files or to the network when `deno` runs it. "
              "`site/latex.py` writes its MathML again from a list of allowed elements and attributes. Its three files agreed with `site/vendor/katex/SHA256SUMS` when this build was made. "
              "In this build: " + ", ".join(f"{number} formulas {'by ' if how != 'shown as TeX' else ''}{how}" for how, number in latex.counts.items()) + "."]
    shown = sum("page" in s for s in sources.values())
    lines += ["", "## Links to the repository on GitHub", "", "On: `site/config.json` says that the repository is public." if repo_public() else "Off: `site/config.json` says that the repository is not public. No file of the build has its address."]
    lines += ["", "## Sources", "", f"{len(sources)} sources, {shown} with a page in this build, {len(sources) - shown} marked as not yet published. "
              f"Reading pages in this build: {', '.join(pages) or 'none (their text is not in the repository yet)'}.", ""]
    return "\n".join(lines)


def front_page(text):
    """app/index.html for the folder above, with the link to the repository beside the title, or without a trace of it."""
    if repo_public():
        if not (SITE / "app/github.svg").is_file():
            stop("config.json says that the repository is public, and app/github.svg is missing")
        text, count = re.subn('<a id="repository"', lambda m: f'{m[0]} href="{GITHUB.rstrip("/")}"', text)
    else:
        text, count = re.subn(r'[ ]*<a id="repository".*?</a>\n', "", text)
    if count != 1:
        stop("app/index.html: one line with the link to the repository is expected")
    return re.sub(r'\b(href|src)="([a-z]+\.(?:js|css|svg))"', r'\1="app/\2"', text)


def main():
    options = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    options.add_argument("--stamp", required=True)
    options.add_argument("--out", type=Path)
    options.add_argument("--test-pages", type=Path, help="folder with Markdown sources of the reading pages, for testing only")
    args = options.parse_args()
    if not NAME.match(args.stamp):
        stop("the stamp may use letters, digits, dot, underscore and dash")
    out = (args.out or REPO.parent / "deploy/builds" / args.stamp).resolve()
    if out == REPO or REPO in out.parents:
        stop("the output folder must be outside the repository")

    files = {}
    for path in sorted((SITE / "app").iterdir()) + sorted((SITE / "data").glob("*.js")):
        if path.name.startswith(".") or path.name == "index.html" or path.name == "github.svg" and not repo_public():
            continue
        text = read(path)
        if path.parent.name == "data" and path.name != "news.js" and (found := latex.FORMULA.search(text.replace("\\\\", "\\"))):
            stop(f"{path.name}: the formula {found[0][:60]}. The texts of this file are shown as they are: write characters such as Σ₁")
        files[path.parent.name + "/" + path.name] = text.encode()
    files["index.html"] = front_page(read(SITE / "app/index.html")).encode()
    sources, texts = load_sources()
    made, pages = all_pages(args.test_pages, sources, texts)
    for name, page in made.items():
        files[name] = page.encode()
    index, panels = load_records(sources, made)
    records.complete(index, principle_codes(), stop)
    files |= {name: dump(panel).encode() for name, panel in panels.items()}
    # The page needs the names and the addresses. Branch, commit and path of the original stay in data/sources.json.
    shown = {key: {k: source[k] for k in ("label", "title", "later", "page") if k in source} for key, source in sources.items()}
    lean = records.build_state(SITE / "data/lean.json", read(REPO / "lean/README.md"), stop)
    slugs, news_texts = news()
    files["data/site.json"] = dump({"stamp": args.stamp, "sources": shown, "pages": pages, "news": slugs, "newsTexts": news_texts, "terms": defined_terms(),
                                    "records": index, "lean": lean, "leanFiles": github("lean", "tree")}).encode()
    files["data/health.json"] = dump({"ok": True, "stamp": args.stamp, "files": len(files) + 1}).encode()
    files = dict(sorted(files.items()))

    problems, facts = inspect(files)
    if problems:
        stop("\n  ".join(["not built:"] + problems))
    site = out / "site"
    if site.is_symlink() or out.is_symlink():
        stop("the output folder is a link")
    if site.exists():
        shutil.rmtree(site)
    for name, body in files.items():
        path = site / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(body)
    (out / "MANIFEST.sha256").write_text("".join(f"{hashlib.sha256(body).hexdigest()}  site/{name}\n" for name, body in files.items()))
    (out / "SECURITY.md").write_text(security(args.stamp, files, facts, sources, pages))
    print(f"{out}: {len(files)} files, {sum(map(len, files.values())):,} bytes, {len(pages)} reading pages, {len(made) - len(pages)} note pages, "
          f"{len(texts)} of {len(sources)} sources with text")
    print("Formulas: " + ", ".join(f"{number} {how}" for how, number in latex.counts.items()))
    for tex, why in latex.refused.items():
        print(f"note: KaTeX did not set {' '.join(tex.split())[:70]}: {why}")


if __name__ == "__main__":
    main()
