"""The records of the principles: read, check strictly, typeset. Used by build.py.

One record is data/principles/<code in lower case, + as -plus>.json; the README there says what the fields mean. This file
turns it into what app/principle.js draws. Every text becomes a tree of nested lists, ["p", {"class": "differs"}, "text",
["math", {}, ...]], so the page never builds elements from a string of HTML. app/record.js has the same list of tags.

Written by Claude (claude-opus-5-6), 1 January 2027.
"""
import json
import re
from html.parser import HTMLParser

import latex

CLASSES = re.compile(r"(?:Pi|Sigma)\^[01]_[1-9]\Z")
# The order of the small buttons above a name. It is the same for every member of a row, so they stay where they are.
ORDER = """F FC PF Q P RW 3Q ET FP S UNF JI BJ EC XM CS PV SH LT LD DD ST FM FB FD GT TD DS
    FR K4 SR IC IM KG UK US FE AP A1 BR IX PH KM KS GS HY EW E2 ETW""".split()

TEXT, LIST, MAYBE = (str,), (list,), (str, type(None))
FIELDS = dict(code=TEXT, name=TEXT, kind=TEXT, family=MAYBE, buttons=LIST, statement_md=TEXT, statement_status=TEXT, statement_note=TEXT,
              statement_source=LIST, statement_basis=TEXT, complexity=(dict,), nature=TEXT, defined_terms=LIST, bounds=LIST, problems=LIST,
              open_questions=LIST, related=LIST, history_md=TEXT, repo_path=MAYBE, source_line=TEXT, reference=MAYBE, review=LIST,
              written_by=TEXT, second_reader=TEXT, readings_not_displayed=LIST) | {"beautiful?": (dict,), "lean?": (dict,)}
# The fields of the objects inside. A question mark stands behind a field that may be absent.
PARTS = {
    "buttons": {"code": TEXT, "reason": TEXT, "how?": TEXT, "checked?": TEXT},
    "complexity": {"written": MAYBE, "text": TEXT, "lower": (dict, type(None)), "source": LIST},
    "defined_terms": {"term": TEXT, "in_statement": (bool,), "page": MAYBE},
    "bounds": {"status": TEXT, "side": TEXT, "main": (bool,), "claim": TEXT, "base_theory": MAYBE, "how": MAYBE, "checked": MAYBE,
               "checked_by?": TEXT, "assumes": TEXT, "remark?": TEXT, "at": MAYBE, "lean?": (dict,), "sources": LIST},
    "problems": {"text": TEXT, "kind": TEXT, "sources": LIST},
    "open_questions": {"text": TEXT, "at": MAYBE, "sources": LIST},
    "related": {"code": MAYBE, "relation": TEXT, "over": TEXT, "how": MAYBE, "sources": LIST, "name?": TEXT, "page?": TEXT},
    "review": {"claim": TEXT, "verdict": TEXT, "summary": TEXT},
    "lower": {"class": TEXT, "over": TEXT, "source": LIST},
    "lean": {"file": TEXT, "name": TEXT, "line": (int,)},
    "beautiful": {"reason": TEXT, "by": TEXT, "date": TEXT},
    # The field `lean` of the record itself. The one above is the theorem of a bound.
    "work": {"extent": TEXT, "theorems": LIST, "open": LIST, "written_by": TEXT},
    "theorems": {"name": TEXT, "file": TEXT, "line": (int,), "says": TEXT, "assumes": TEXT, "checked": TEXT},
    "open": {"text": TEXT, "sources": LIST},
}
HOW = {"paper argument": ("draft", "checked by a second reader"), "Lean-checked": ("Lean-checked",), "announced in the literature": ("announced",),
       "proved in the literature": ("published", "claimed in a manuscript")}
WORDS = {
    "kind": ("ours", "literature"),
    "statement_status": ("complete", "not available in the sources"),
    "statement_basis": ("repository text", "cited work read", "repository note", "site entry only"),
    "nature": ("combinatorial statement", "model-fragment construction", "other"),
    "second_reader": ("confirmed against the source", "corrected", "could not be confirmed"),
    "status": ("proved", "conjectured", "open"),
    "side": ("upper", "lower", "exact"),
    "extent": ("bounds checked", "partly formalized", "related statement only", "drafts only"),
    "verdict": ("holds as written", "holds with repairs named", "does not hold", "holds", "refuted"),
}
PROBLEMS = ("counterexample to the printed text", "true for a trivial reason", "elementary proof of the printed text",
            "printed claims that cannot both hold", "gap in the cited proof", "refuted", "retracted", "corrected")

# The folders of the Lean packages, the inner one first, and the names of their builds in lean/README.md.
PACKAGES = {"lean/replay-windows/steel/": "replaySteel", "lean/replay-windows/": "replay", "lean/cardinals/": "cardinals"}


class Tree(HTMLParser):
    """The checked HTML of one text as nested lists. TeX annotations are left out. Anything unexpected is a ValueError."""
    TAGS = set("p strong em ul ol li a span math mrow mi mo mn mtext msub msup msubsup mfrac mspace msqrt mover mtable mtr mtd mroot munder munderover mstyle mphantom".split())
    ATTRS = set("class display mathvariant stretchy width linethickness start form lspace rspace href minsize maxsize scriptlevel displaystyle".split())
    LINK = re.compile(r"#[\w/+-]+\Z|(?:note|review)/[\w-]+\.html(?:#[^\s\"<>]*)?\Z|https://[^\s\"<>]+\Z")

    def __init__(self, allowed=None):
        super().__init__()
        self.allowed, self.root, self.skipped = allowed or self.TAGS, [], 0
        self.open = [self.root]

    def handle_starttag(self, tag, attrs):
        if tag == "annotation":
            self.skipped += 1
        if self.skipped or tag in ("semantics", "article"):
            return
        if tag not in self.allowed:
            raise ValueError(f"<{tag}> is not allowed here")
        given = {k: v or "" for k, v in attrs if k != "rel"}
        for key, value in given.items():
            if key not in self.ATTRS or key == "href" and not self.LINK.match(value):
                raise ValueError(f"{key}={value!r} on <{tag}> is not allowed")
        node = [tag, given]
        self.open[-1].append(node)
        self.open.append(node)

    def handle_endtag(self, tag):
        if tag == "annotation":
            self.skipped -= 1
        elif not self.skipped and tag not in ("semantics", "article"):
            self.open.pop()

    def handle_data(self, text):
        inside = self.open[-1]
        if self.skipped or not text.strip(" \n\t") and (inside is self.root or inside[0] in ("ul", "ol", "li") or inside[0].startswith("m") and inside[0] != "mtext"):
            return
        inside.append(text)


def texts(node):
    return node if isinstance(node, str) else "".join(texts(x) for x in node[2:])


def close_up(nodes):
    """Keeps a comma or full stop on the line of the formula before it."""
    made = []
    for node in nodes:
        if isinstance(node, str) and made and made[-1][0] == "math" and made[-1][1].get("display") != "block":
            mark = re.match(r"[,.;:)?!’”]+", node)
            if mark:
                made[-1] = ["span", {"class": "closed"}, made[-1], mark[0]]
                node = node[mark.end():]
                if not node:
                    continue
        elif not isinstance(node, str) and node[0] != "math":
            node = node[:2] + close_up(node[2:])
        made.append(node)
    return made


def load(folder, tools):
    """Every record, checked and typeset: (the index for data/site.json, the files of the build by name).

    `tools` has what belongs to build.py: stop, typeset, repo_file, near(path) for the address of the page made from a
    file, row(id) whether the map has that row, row_of(path) for a page in definitions/,
    references (keys), listed(code, kind), section(page, heading), label(path) for the short name of a note, read, github (the address of the repository while it is public, else None) and private(text)."""
    raw = {}
    for path in sorted(folder.glob("*.json")):
        def stop(field, why, name=path.name):
            tools.stop(f"data/principles/{name}: {field}: {why}")
        try:
            record = json.loads(tools.read(path))
        except json.JSONDecodeError as error:
            stop("file", error)
        shape(record, stop)
        code = record["code"]
        if path.stem != code.lower().replace("+", "-plus"):
            stop("code", f"{code} does not fit the name of the file")
        if not tools.listed(code, record["kind"]):
            stop("kind", f"{code} is not {record['kind']} in the catalog")
        if tools.private(json.dumps(record, ensure_ascii=False)):
            stop("file", "a private address")
        raw[code] = (path.stem, record, stop)
    tools.recorded = set(raw)
    pages = {record["repo_path"]: code for code, (_, record, _) in raw.items() if record["repo_path"]}
    index, files = {}, {}
    for code, (stem, record, stop) in raw.items():
        row, reasons = buttons(code, raw, stop)
        index[code] = {"file": stem, "name": record["name"], "row": row, "why": reasons, "nature": record["nature"],
                       "support": sorted({b["checked"] for b in record["bounds"] if b["status"] == "proved"})}
        if "beautiful" in record:
            index[code]["beautiful"] = record["beautiful"]
        if extent(record):
            index[code]["leanExtent"] = extent(record)
        if record["complexity"]["written"]:
            index[code]["class"] = record["complexity"]["written"]
        if record["source_line"]:
            index[code]["line"] = Texts(tools, pages, stop).inline("source_line", record["source_line"])
        files[f"data/principles/{stem}.json"] = made(record, tools, pages, stop, raw.get(record["family"], (None, None))[1])
    return index, files


def complete(index, codes, stop):
    """Every principle of the atlas has a record. Without one its panel would have nothing to show."""
    missing = [code for code in codes if code not in index]
    if missing:
        stop("data/principles: no record for " + ", ".join(missing))


def shape(record, stop):
    """All fields and no others, with the right types and the allowed words."""
    def fields(value, wanted, where):
        if not isinstance(value, dict):
            stop(where, "not an object")
        names = {k.rstrip("?") for k in wanted}
        for key in value:
            if key not in names:
                stop(where + key, "unknown field")
        for key, types in wanted.items():
            name = key.rstrip("?")
            if name not in value:
                if not key.endswith("?"):
                    stop(where + name, "missing")
                continue
            # True is an int for Python.
            if not isinstance(value[name], types) or isinstance(value[name], bool) and bool not in types:
                stop(where + name, "wrong type")
            if name in WORDS and name not in ("kind",) and value[name] not in WORDS[name]:
                stop(where + name, f"{value[name]!r} is not one of the allowed words")
    fields(record, FIELDS, "")
    if record["kind"] not in WORDS["kind"]:
        stop("kind", record["kind"])
    fields(record["complexity"], PARTS["complexity"], "complexity.")
    lower = record["complexity"]["lower"]
    if lower:
        fields(lower, PARTS["lower"], "complexity.lower.")
    if "beautiful" in record:
        fields(record["beautiful"], PARTS["beautiful"], "beautiful.")
        if not all(text.strip() for text in record["beautiful"].values()):
            stop("beautiful", "needs a reason, a judge and a date")
    for name in (record["complexity"]["written"], lower and lower["class"]):
        if name and not CLASSES.match(name):
            stop("complexity", f"{name!r} is not a class such as Pi^0_2")
    # The class stands beside the name in every list, so the record has to say where it comes from, or why there is none.
    if not (record["complexity"]["text"] or record["complexity"]["written"] and record["complexity"]["source"]):
        stop("complexity.text", "a class needs a source or a reason in words, and a missing class needs a reason")
    for part in ("buttons", "defined_terms", "bounds", "problems", "open_questions", "related", "review"):
        for n, item in enumerate(record[part]):
            fields(item, PARTS[part], f"{part}[{n}].")
    for n, bound in enumerate(record["bounds"]):
        where = f"bounds[{n}]"
        if bound["how"] is not None and bound["how"] not in HOW:
            stop(where + ".how", repr(bound["how"]))
        if bound["status"] == "proved" and bound["checked"] not in HOW.get(bound["how"], ()) or bound["status"] != "proved" and bound["checked"] is not None:
            stop(where + ".checked", f"{bound['checked']!r} does not fit {bound['status']}, {bound['how']}")
        if (bound["how"] == "Lean-checked") != ("lean" in bound):
            stop(where + ".lean", "needed for a Lean-checked bound, and only there")
        if "lean" in bound:
            fields(bound["lean"], PARTS["lean"], where + ".lean.")
        if not bound["sources"]:
            stop(where + ".sources", "empty")
    lean_work(record, fields, stop)
    for n, problem in enumerate(record["problems"]):
        if problem["kind"] not in PROBLEMS:
            stop(f"problems[{n}].kind", repr(problem["kind"]))
    if (record["statement_status"] == "complete") != bool(record["statement_md"].strip()):
        stop("statement_md", "does not fit statement_status")
    if not record["statement_md"] and not record["statement_note"]:
        stop("statement_note", "says what is missing when there is no statement")
    if record["kind"] == "literature" and not (record["source_line"] and record["reference"]):
        stop("reference", "missing for a principle from the literature")


def extent(record):
    """How far the work in Lean goes: a word of the field `lean`, or None. Bounds checked in Lean need no field for it."""
    if any(b["how"] == "Lean-checked" for b in record["bounds"]):
        return "bounds checked"
    return record["lean"]["extent"] if "lean" in record else None


def lean_work(record, fields, stop):
    """The field `lean`: results in Lean that are no bounds, and what is still open there."""
    if "lean" not in record:
        # Work in Lean that only a remark mentions would leave the panel saying that there is none.
        told = [x["sources"] for part in ("bounds", "open_questions", "problems") for x in record[part]]
        if not extent(record) and (any(s.startswith("lean/") for sources in told for s in sources) or "](lean/" in record["history_md"]):
            stop("lean", "missing: the record names a file in lean/. Say what Lean checks and what is open there")
        return
    work = record["lean"]
    fields(work, PARTS["work"], "lean.")
    for part in ("theorems", "open"):
        for n, item in enumerate(work[part]):
            fields(item, PARTS[part], f"lean.{part}[{n}].")
    if (work["extent"] == "bounds checked") != any(b["how"] == "Lean-checked" for b in record["bounds"]):
        stop("lean.extent", f"{work['extent']!r} does not fit the bounds: \"bounds checked\" needs a Lean-checked bound, and the other words need that there is none")
    if not work["theorems"] and work["extent"] != "bounds checked":
        stop("lean.theorems", "empty")
    if work["extent"] != "bounds checked" and (work["extent"] == "drafts only") == any(x["checked"] == "Lean-checked" for x in work["theorems"]):
        stop("lean.extent", f"{work['extent']!r} does not fit the theorems: \"drafts only\" when none of them is Lean-checked, another word when one is")
    if not work["open"] and work["extent"] != "bounds checked":
        stop("lean.open", "empty: say what is not in Lean")
    if not work["written_by"].strip():
        stop("lean.written_by", "empty")
    names = [(b["lean"]["file"], b["lean"]["name"].split(".")[-1]) for b in record["bounds"] if "lean" in b]
    for n, item in enumerate(work["theorems"]):
        if item["checked"] not in ("Lean-checked", "draft"):
            stop(f"lean.theorems[{n}].checked", f"{item['checked']!r} is not one of the allowed words")
        if (item["file"], item["name"].split(".")[-1]) in names:
            stop(f"lean.theorems[{n}]", f"{item['name']} stands twice. The theorem of a bound is listed by itself")
        names.append((item["file"], item["name"].split(".")[-1]))
    for n, item in enumerate(work["open"]):
        if not item["sources"]:
            stop(f"lean.open[{n}].sources", "empty")


def buttons(code, raw, stop):
    """The row of one principle in groups, and why each of the others is there. Members of one group are equivalent or of
    the same strength; the rest stand apart. Groups do not depend on which member is showing."""
    record = raw[code][1]
    if not record["buttons"]:
        return [], {}
    given = [b["code"] for b in record["buttons"]]
    if code in given or len(set(given)) != len(given) or any(c not in ORDER for c in [code, *given]) or given != sorted(given, key=ORDER.index):
        stop("buttons", "not the other members of a row in its order")
    why = {}
    for b in record["buttons"]:
        other = b["code"]
        if b["reason"] not in ("variant", "same strength") and not re.match(r"equivalent over \S", b["reason"]):
            stop("buttons", repr(b["reason"]))
        if (b["reason"] == "variant") == ("checked" in b):
            stop("buttons", f"{other}: an equivalence says how it is known, a variant does not")
        if other in raw and [(x["reason"], x.get("checked")) for x in raw[other][1]["buttons"] if x["code"] == code] != [(b["reason"], b.get("checked"))]:
            stop("buttons", f"{other} does not say the same about {code}")
        why[other] = b["reason"] + (f" ({b['checked']})" if "checked" in b else "")
    row = sorted([code, *given], key=ORDER.index)
    group = {c: c for c in row}
    for a in row:
        for b in raw[a][1]["buttons"] if a in raw else []:
            if b["reason"] != "variant" and b["code"] in group:
                old, new = group[b["code"]], group[a]
                group = {c: new if g == old else g for c, g in group.items()}
    size = {c: list(group.values()).count(group[c]) for c in row}
    parts = [[row[0]]]
    for a, b in zip(row, row[1:]):
        if group[a] == group[b] or size[a] == size[b] == 1:
            parts[-1].append(b)
        else:
            parts.append([b])
    return parts, why


class Texts:
    """Typesets the texts of one record."""
    def __init__(self, tools, pages, stop):
        self.tools, self.pages, self.stop = tools, pages, stop

    def near(self, path):
        if path in self.pages:
            return "#map/" + self.pages[path]
        row = self.tools.row_of(path)
        return "#map/" + row if row else self.tools.near(path)

    def tree(self, field, text, allowed=None):
        if re.search(r"^#|<[a-zA-Z/!]|^\s*```|!\[|^\||https?://", latex.FORMULA.sub("", text), re.M):
            self.stop(field, "headings, HTML, images, tables, code and web addresses are not allowed")
        html, _, unknown, _ = self.tools.typeset("data/principles", "", text, self.near)
        if unknown:
            self.stop(field, "formula: " + "; ".join(unknown))
        # An address in the program has one part after #. A section of such a page has none of its own.
        html = re.sub(r'href="(#[^"#]+)#[^"]*"', r'href="\1"', html)
        parser = Tree(allowed)
        try:
            parser.feed(html)
            parser.close()
        except ValueError as error:
            self.stop(field, error)
        return close_up(parser.root)

    def inline(self, field, text):
        """A sentence or two: the content of the one paragraph, without the paragraph."""
        made = self.tree(field, text)
        if [x[0] for x in made] != ["p"]:
            self.stop(field, "not one paragraph")
        return made[0][2:]

    def marked(self, field, text):
        """The statement. [[differs]] at the start of a paragraph or list item becomes a class of it. An item is marked as
        a whole, with the formulas in it."""
        # Markdown wants an empty line between an indented paragraph and the next item of its list.
        made = self.tree(field, re.sub(r"^( {4}.*\S.*)\n(?=(?:\d+\.|-) )", r"\1\n\n", text, flags=re.M))

        def walk(node):
            if isinstance(node, str):
                if re.search(r"\n\s*(?:\d+\.|[-*]) ", node):
                    self.stop(field, "a list item inside a paragraph: " + node.strip()[:60])
                return
            if len(node) > 2 and isinstance(node[2], str) and node[2].lstrip().startswith("[[differs]]") and node[0] in ("p", "li"):
                node[1]["class"] = "differs"
                node[2] = node[2].lstrip().removeprefix("[[differs]]").lstrip()
            for child in node[2:]:
                walk(child)
            if node[0] == "li" and not isinstance(node[2], str) and node[2][1].get("class") == "differs":
                node[1]["class"] = node[2][1].pop("class")
        for node in made:
            walk(node)
        if "[[" in "".join(map(texts, made)):
            self.stop(field, "[[ is left in the text")
        return made

    def compare(self, field, made, record, base):
        """A statement with marks: every block without a mark stands word for word in the base statement of the family, up
        to the name of the principle. So no difference goes without a mark."""
        def blocks(nodes):
            for node in nodes:
                if node[0] in ("ul", "ol"):
                    yield from node[2:]
                else:
                    yield node

        def key(node, code):
            return json.dumps(node, ensure_ascii=False).replace(f"Principle {code}.", "Principle.")
        known = {key(node, base["code"]) for node in blocks(Texts(self.tools, self.pages, self.stop).marked(field, base["statement_md"]))}
        for node in blocks(made):
            if node[1].get("class") != "differs" and key(node, record["code"]) not in known:
                self.stop(field, f"differs from {base['code']} without a mark: " + texts(node).strip()[:60])

    def link(self, field, name):
        """What the page shows for a source. None for the data of this site, which is no source for a reader."""
        tools = self.tools
        if "/" not in name:
            if name not in tools.references:
                self.stop(field, f"unknown reference {name}")
            return {"ref": name}
        path, _, section = name.partition("#")
        file = tools.repo_file(path)
        if not file:
            self.stop(field, f"no file {path}")
        if path.startswith("site/"):
            return None
        title = re.search(r"^# (.+)$", tools.read(file), re.M) if path.endswith(".md") else None
        made = {"label": re.sub(r"[\\`*$]", "", title[1]).strip() if title else path.rsplit("/", 1)[-1], "path": path}
        made["label"] = re.sub(r"^Summary of two reports: (.)", lambda m: m[1].upper(), made["label"])
        row, page = tools.row_of(path), tools.near(path)
        if page:
            made["href"] = tools.section(page, section)
            made["label"] = tools.label(path) or made["label"]
        elif path in self.pages:
            made["entry"] = self.pages[path]
        elif row:
            made["href"] = "#map/" + row
        elif tools.github:
            made["href"] = f"{tools.github}blob/main/{path}" + (f"#{section}" if section else "")
        return made

    def theorem(self, field, lean):
        """The name of a theorem in Lean with its file, and the address of its line while the repository is public."""
        file = self.tools.repo_file(lean["file"])
        lines = self.tools.read(file).splitlines() if file else []
        if not 0 < lean["line"] <= len(lines) or not re.search(rf"(?<![\w']){re.escape(lean['name'].split('.')[-1])}(?![\w'])", lines[lean["line"] - 1]):
            self.stop(field, f"line {lean['line']} of {lean['file']} does not name {lean['name']}")
        if not any(lean["file"].startswith(folder) for folder in PACKAGES):
            self.stop(field, f"{lean['file']} is in none of the folders {', '.join(PACKAGES)}")
        made = {"name": lean["name"], "file": lean["file"]}
        if self.tools.github:
            made["href"] = f"{self.tools.github}blob/main/{lean['file']}#L{lean['line']}"
        return made

    def links(self, field, names):
        made = [self.link(field, name) for name in names]
        return [x for n, x in enumerate(made) if x and x not in made[:n]]


def made(record, tools, pages, stop, base):
    """What the page gets for one principle. `base` is the record of the base principle of its family, if it has one."""
    work = Texts(tools, pages, stop)
    statement = work.marked("statement_md", record["statement_md"]) if record["statement_md"] else []
    differs = "[[differs]]" in record["statement_md"]
    if differs:
        if not base or base is record:
            stop("statement_md", "[[differs]] in a principle without a base")
        work.compare("statement_md", statement, record, base)

    def at(where, row):
        if row is not None and not tools.row(row):
            stop(where + ".at", f"no row {row} on the map")
        return row
    bounds = []
    for n, b in enumerate(record["bounds"]):
        where = f"bounds[{n}]"
        item = {k: b[k] for k in ("status", "side", "main", "how", "checked")} | {
            "claim": work.inline(where + ".claim", b["claim"]), "at": at(where, b["at"]), "sources": work.links(where + ".sources", b["sources"])}
        if b["base_theory"]:
            item["over"] = theory(work, where + ".base_theory", b["base_theory"])
        if b["assumes"]:
            item["assumes"] = work.inline(where + ".assumes", b["assumes"])
        if b.get("remark"):
            item["remark"] = work.inline(where + ".remark", b["remark"])
        if b.get("checked_by"):
            item["reader"] = b["checked_by"]
        if "lean" in b:
            item["lean"] = work.theorem(where + ".lean", b["lean"])
        bounds.append(item)
    related, pages_of = [], tools.recorded
    checked = {b["code"]: b.get("checked") for b in record["buttons"]}
    for n, x in enumerate(record["related"]):
        where = f"related[{n}]"
        if x["code"] is None and not (x.get("name") and x.get("page")) or x["code"] is not None and x["code"] not in ORDER and x["code"] not in pages_of:
            stop(where + ".code", "a code of the site, or null with a name and a page")
        item = {"code": x["code"], "text": work.inline(where + ".relation", x["relation"]), "how": checked.get(x["code"]) or x["how"]}
        if x["over"]:
            item["over"] = theory(work, where + ".over", x["over"])
        proofs = [s for s in x["sources"] if s.startswith("lean/") and s.endswith(".lean")]
        if tools.github and item["how"] == "Lean-checked" and proofs:
            item["lean"] = f"{tools.github}blob/main/{proofs[0]}"
        if x["code"] is None:
            page = work.link(where + ".page", x["page"])
            item["name"] = x["name"]
            if "href" in page:
                item["href"] = page["href"]
        related.append(item)
    for b in record["buttons"]:
        if b["code"] not in [x["code"] for x in record["related"]]:
            stop("related", f"no line for the button {b['code']}")
    for n, term in enumerate(record["defined_terms"]):
        if term["page"] and not tools.repo_file(term["page"]):
            stop(f"defined_terms[{n}].page", f"no file {term['page']}")
    reviews = []
    for n, x in enumerate(record["review"]):
        link = work.link(f"review[{n}].summary", x["summary"])
        reviews.append({"claim": work.inline(f"review[{n}].claim", x["claim"]), "verdict": x["verdict"], "summary": link})
    problems = [{"text": work.inline(f"problems[{n}].text", x["text"]), "kind": x["kind"], "sources": work.links(f"problems[{n}].sources", x["sources"])}
                for n, x in enumerate(record["problems"])]
    questions = [{"text": work.inline(f"open_questions[{n}].text", x["text"]), "at": at(f"open_questions[{n}]", x["at"]),
                  "sources": work.links(f"open_questions[{n}].sources", x["sources"])} for n, x in enumerate(record["open_questions"])]
    lean = None
    if extent(record):
        given = record.get("lean", {"theorems": [], "open": [], "written_by": ""})
        theorems = []
        for n, x in enumerate(given["theorems"]):
            where = f"lean.theorems[{n}]"
            item = work.theorem(where, x) | {"says": work.inline(where + ".says", x["says"]), "checked": x["checked"]}
            if x["assumes"]:
                item["assumes"] = work.inline(where + ".assumes", x["assumes"])
            theorems.append(item)
        used = [x["file"] for x in theorems] + [b["lean"]["file"] for b in bounds if "lean" in b]
        lean = {"extent": extent(record), "theorems": theorems, "writer": given["written_by"],
                "packages": sorted({next(name for folder, name in PACKAGES.items() if file.startswith(folder)) for file in used}),
                "open": [{"text": work.inline(f"lean.open[{n}].text", x["text"]), "sources": work.links(f"lean.open[{n}].sources", x["sources"])}
                         for n, x in enumerate(given["open"])]}
    everything = list(record["statement_source"]) + record["complexity"]["source"]
    for part in ("bounds", "problems", "open_questions", "related"):
        everything += [s for x in record[part] for s in x["sources"]]
    if record["reference"]:
        everything.insert(0, record["reference"])
    summaries = {x["summary"] for x in record["review"]}
    sources = []
    for link in work.links("sources", [s for s in everything if s.split("#")[0] not in summaries and s.split("#")[0] != record["repo_path"]]):
        # One line for each work, also when several of its sections are cited.
        if not any((link.get("path"), link.get("ref")) == (x.get("path"), x.get("ref")) for x in sources):
            sources.append(dict(link, href=link["href"].split("#")[0]) if link.get("href", "").startswith(("note/", "review/")) else link)
    lower = record["complexity"]["lower"]
    out = {
        "code": record["code"], "basis": record["statement_basis"], "statement": statement, "base": base["code"] if differs else None,
        "note": work.inline("statement_note", record["statement_note"]) if record["statement_note"] else [],
        "from": work.links("statement_source", record["statement_source"]), "bounds": bounds, "problems": problems, "questions": questions, "related": related, "lean": lean,
        "history": work.tree("history_md", record["history_md"]) if record["history_md"].strip() else [], "sources": sources, "reviews": reviews,
        "page": work.link("repo_path", record["repo_path"]) if record["repo_path"] else None,
        "complexity": {"written": record["complexity"]["written"], "stated": bool(record["complexity"]["source"]), "text": work.inline("complexity.text", record["complexity"]["text"]) if record["complexity"]["text"] else [],
                       "lower": {"class": lower["class"], "over": theory(work, "complexity.lower.over", lower["over"])} if lower else None},
        "nature": record["nature"], "writer": record["written_by"], "reader": record["second_reader"],
    }
    if out["page"]:
        out["page"].pop("entry", None)
        if tools.github:
            out["page"]["href"] = f"{tools.github}blob/main/{record['repo_path']}"
    return out


def theory(work, field, name):
    """The name of a theory as a tree. Plain names such as ACA_0 and RCA0 get their lowered digit."""
    return work.inline(field, name) if "$" in name else [re.sub(r"(?<=[A-Z])_?0\b", "₀", name)]


def build_state(path, readme, stop):
    """data/lean.json holds the line about the build of each Lean package, and the sentence about readings by humans. Both
    have to stand in lean/README.md."""
    given = json.loads(path.read_text(encoding="utf-8"))
    lines = dict(re.findall(r"^CI: `(\w+)`: (.+)$", readme, re.M))
    if given["states"] != lines:
        stop("data/lean.json: lean/README.md now gives another build state. Copy the new lines: " + json.dumps(lines))
    if given["review"] not in readme:
        stop(f"data/lean.json: lean/README.md does not say {given['review']!r} any more. Copy the sentence that it has now")
    return {"review": given["review"], "states": given["states"]}
