#!/usr/bin/env python3
"""Rebuild the tables in reviews/INDEX.md from the review summaries.

    python3 tools/reviews_index.py            rewrite the tables
    python3 tools/reviews_index.py --check    change nothing; exit code 1 if the page is out of date

It reads every reviews/*-summary.md, every reviews/<folder>/summary.md and every ledger entry, and replaces the text
between the two marker lines of reviews/INDEX.md. Nothing outside the markers is touched. It copies what the summaries say and decides nothing itself,
with one exception: the principle column comes from the name of the summary's file or folder (see PAGES and EXTRA below).
A summary of a single report is listed on its own line below the table and is not counted: the count is of claims with at
least two readers.
Exit code 2 means that a summary could not be read in full; the page is then left as it was.
Standard library only. Written by Claude (claude-opus-5-6), 31 December 2026; folders added 1 January 2027.
"""
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REVIEWS = ROOT / "reviews"
INDEX = REVIEWS / "INDEX.md"
BEGIN = "<!-- reviews_index.py: begin. Do not edit by hand between the markers. -->"
END = "<!-- reviews_index.py: end -->"
VERDICTS = ("holds as written", "holds with repairs named", "gap", "wrong")

# A file name starts with the code of its principle, which is also the name of the page. These names differ.
PAGES = {"lp": "lp-plus", "ps": "partial-swaps", "d": "deletion", "a": "arrows", "square": "f"}
# Further principles that a claim is about, by the name of the review. Add a line when a new review needs one.
EXTRA = {
    "f-expression-and-partial-forms": ["fc", "pf"],
    "f-tree-algebra": ["q"],
    "f-partial-domain": ["p"],
    "fc-to-f-in-pa": ["f"],
    "missing-ranks-and-xm": ["ec", "xm"],
    "remarkable-one-request": ["deletion", "partial-swaps"],
    "wider-greedy-kernels-exact-strength": ["gw"],
    "wider-one-infinite-family": ["deletion"],
    "nearby-versions-refuted": ["arrows", "et"],
    "rw-below-laver-periods": ["lt"],
    "rw-equivalent-forms": ["3q", "et", "fp"],
    "three-first-moved": ["deletion"],
    "four-first-moved": ["deletion"],
    "one-interval-full-words": ["partial-swaps"],
    "search-large-notions": ["lt", "l2"],
    "even-first-moved": ["deletion"],
    "bounded-gaps-first-moved": ["deletion"],
    "largest-first-implies-r": ["partial-swaps"],
    "search-virtual-notions": ["partial-swaps"],
    "inner-moves-weak-form": ["partial-swaps"],
}


def cell(text):
    return " ".join(text.split()).replace("|", "\\|")


def field(text, name, path):
    found = re.search(rf"^{name}:[ \t]*(\S.*)$", text, re.M)
    if not found:
        raise ValueError(f"{path.name}: no line '{name}: ...'")
    return found.group(1).strip()


def principles(slug):
    """Links to the pages of the principles, from the leading parts of the file name."""
    pages = []
    for part in slug.split("-"):
        page = PAGES.get(part, part)
        if not (ROOT / "principles" / f"{page}.md").is_file():
            break
        if page not in pages:
            pages.append(page)
    pages += [p for p in EXTRA.get(slug, []) if p not in pages]
    links = []
    for page in pages:
        title = (ROOT / "principles" / f"{page}.md").read_text(encoding="utf-8").splitlines()[0]
        links.append(f"[{cell(title.lstrip('# '))}](../principles/{page}.md)")
    return "<br>".join(links) or "see the summary"


def readers(text, path):
    """The rows of the table of verdicts: (letter, reader, verdict)."""
    rows = [[c.strip() for c in line.strip().strip("|").split("|")]
            for line in text.splitlines() if line.startswith("|")]
    start = next((i for i, r in enumerate(rows) if r[:3] == ["report", "reader", "verdict"]), None)
    if start is None:
        raise ValueError(f"{path.name}: no table with the columns report, reader, verdict")
    out = []
    for row in rows[start + 2:]:
        if len(row) < 3 or not re.fullmatch(r"[a-z](, on the (repaired|revised) text|, an attempt to break (it|one part))?", row[0]):
            break
        out.append(row[:3])
    if not out:
        raise ValueError(f"{name_of(path)}: no reader in the table of verdicts")
    return out


def remark(text):
    """What the summary says right after its verdict line: the first paragraph, and any other one before the next
    heading that names an assumption."""
    after = re.split(r"^verdict:.*$", text, maxsplit=1, flags=re.M)[1].split("\n## ")[0]
    blocks = [b.strip() for b in re.split(r"\n\s*\n", after) if b.strip()]
    if not blocks:
        return ""
    first = " ".join(blocks[0].split())
    if first.endswith(":") and len(blocks) > 1 and blocks[1].startswith("- "):
        first += " " + "; ".join(" ".join(i.split()) for i in re.split(r"^- ", blocks[1], flags=re.M) if i.strip()) + "."
    more = [" ".join(b.split()) for b in blocks[1:]
            if re.search(r"\bassum|on trust", b) and not b.startswith(("-", "|")) and " ".join(b.split()) not in first]
    return " ".join([first, *more])


def name_of(path):
    """The path of a summary below reviews/, as the index links it."""
    return path.relative_to(REVIEWS).as_posix()


def slug_of(path):
    """The name of a review without date, agent and ending: from the folder, or else from the file name."""
    if path.parent != REVIEWS:
        return path.parent.name
    return re.sub(r"^\d{4}-\d\d-\d\d-[a-z]+-|-summary\.md$", "", path.name)


def relink(text, path):
    """Make the relative links of a summary in a folder right for a page that lies directly in reviews/."""
    if path.parent == REVIEWS:
        return text

    def new(found):
        target, mark, anchor = found.group(1).partition("#")
        if re.match(r"[a-z]+:", target):
            return found.group(0)
        full = os.path.normpath(os.path.join(path.parent.name, target or path.name))
        return f"]({full}{mark}{anchor})"
    return re.sub(r"\]\(([^)\s]+)\)", new, text)


def ledger_entries(name, slug):
    """Ledger entries about this review (by file name, or linked above their first heading) that ask for work."""
    out = []
    for path in sorted((ROOT / "ledger").glob("2*.md")):
        text = path.read_text(encoding="utf-8")
        wanted = re.search(r"^for:[ \t]*(codex|claude|anyone)\b", text, re.M)
        about = path.stem.endswith(("-review-" + slug, "-research-" + slug)) or name in text.split("\n## ")[0]
        if about and wanted:
            status = field(text, "status", path)
            out.append(f"[yes](../ledger/{path.name}), for {wanted.group(1)}, {status}")
    return "<br>".join(out) or "no"


def build():
    rows, claims, single, count = [], [], [], dict.fromkeys(VERDICTS, 0)
    summaries = sorted(REVIEWS.glob("*-summary.md")) + sorted(REVIEWS.glob("*/summary.md"))
    for path in summaries:
        text, name = relink(path.read_text(encoding="utf-8"), path), name_of(path)
        title = re.sub(r"^#\s*(Summary of \w+ reports?:\s*)?", "", text.splitlines()[0])
        title = cell(title[:1].upper() + title[1:])
        slug = slug_of(path)
        verdict = field(text, "verdict", path)
        kind = next((v for v in VERDICTS if verdict.startswith(v)), None)
        if kind is None:
            raise ValueError(f"{name}: unknown verdict '{verdict}'")
        found = readers(text, path)
        if len(found) < 2:
            single.append(f"- {title} ([summary]({name})). One reader, {found[0][1]}. Verdict: **{verdict}**. "
                          f"Principle: {principles(slug)}. Ledger entry for the author: {ledger_entries(name, slug)}.")
            continue
        count[kind] += 1
        each = "<br>".join(f"{a}, {cell(r)}: {cell(v)}" for a, r, v in found)
        rows.append(f"| {title} | {principles(slug)} | {each} | **{cell(verdict)}** | {ledger_entries(name, slug)} "
                    f"| [summary]({name}) |")
        claims.append(f"- **{title}** ([summary]({name}))\n"
                      f"  - Claim: {' '.join(field(text, 'claim', path).split())}\n"
                      f"  - Verdict: {verdict}. {remark(text)}".rstrip())
    done = {p.name[: -len("-summary.md")] for p in summaries}
    waiting = sorted(p for p in REVIEWS.glob("2*.md") if p not in summaries
                     and re.sub(r"(-[a-z])?\.md$", "", p.name) not in done)
    total = "; ".join(f"{n} \"{v}\"" for v, n in count.items())
    lines = [f"**{len(rows)} reviewed claims.** Combined verdicts: {total}.", "",
             "| claim | principle | the readers' verdicts | combined verdict | ledger entry for the author | report |",
             "|---|---|---|---|---|---|", *rows, ""]
    if single:
        lines += ["**Read by one reader only, and not counted above:**", "", *single, ""]
    if waiting:
        lines += ["Reports that no summary covers yet: " + ", ".join(f"[{p.stem}]({p.name})" for p in waiting) + ".", ""]
    lines += ["## The exact claims, with the remarks beside each verdict", "",
              "Copied from the summaries, with \"I\" for the writer of the summary. Letters such as L or D are names that the "
              "summary gives to files. A summary can name further assumptions in its last section, \"Status\".", "", *claims]
    return "\n".join(lines)


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        print(__doc__)
        return 2
    try:
        page = INDEX.read_text(encoding="utf-8")
        if page.count(BEGIN) != 1 or page.count(END) != 1 or page.index(BEGIN) > page.index(END):
            raise ValueError("INDEX.md: the two marker lines are missing or repeated")
        new = page.split(BEGIN)[0] + BEGIN + "\n\n" + build() + "\n\n" + END + page.split(END)[1]
    except (OSError, ValueError) as error:
        print(f"reviews_index: {error}", file=sys.stderr)
        return 2
    if "--check" in sys.argv:
        print("up to date" if new == page else "out of date: run python3 tools/reviews_index.py")
        return 0 if new == page else 1
    INDEX.write_text(new, encoding="utf-8")
    print(re.search(r"\*\*(\d+ reviewed claims)", new).group(1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
