"""The build refuses a record of a principle that breaks a rule. Used by run.py.

Each case changes one thing in a copy of the record of F, in a temporary folder. Nothing in the repository is changed.
Written by Claude (claude-opus-5-6), 1 January 2027.
"""
import copy
import json
import sys
import tempfile
from pathlib import Path

SITE = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(SITE)]
import build  # noqa: E402


def cases(good):
    def change(name, expected, edit):
        record = copy.deepcopy(good)
        edit(record)
        return name, expected, record
    lean = next(n for n, b in enumerate(good["bounds"]) if "lean" in b)
    draft = next(n for n, b in enumerate(good["bounds"]) if b["checked"] == "draft")
    yield change("HTML in the statement", "statement_md", lambda r: r.update(statement_md=r["statement_md"] + "\n\n<script>x</script>\n"))
    yield change("a heading", "statement_md", lambda r: r.update(statement_md="# F\n\n" + r["statement_md"]))
    yield change("an unknown formula", "formula", lambda r: r.update(statement_md=r["statement_md"] + "\n\n$\\nosuchcommand$\n"))
    yield change("a marker that stays", "[[", lambda r: r.update(statement_md=r["statement_md"] + "\n\nA [[differs]] B\n"))
    yield change("an item lost in a paragraph", "list item", lambda r: r.update(statement_md=r["statement_md"] + "\n\nText\n2. item\n"))
    yield change("a web address", "history_md", lambda r: r.update(history_md="See https://example.org/."))
    yield change("a script address", "", lambda r: r.update(history_md="See [this](javascript:alert)."))
    yield change("an unknown field", "unknown field", lambda r: r.update(comment="x"))
    yield change("a beautiful principle without a reason", "missing", lambda r: r.update(beautiful={"by": "x", "date": "x"}))
    yield change("a beautiful principle with an empty reason", "needs a reason", lambda r: r.update(beautiful={"reason": " ", "by": "x", "date": "x"}))
    yield change("a missing field", "missing", lambda r: r.pop("history_md"))
    yield change("a wrong type", "wrong type", lambda r: r["bounds"][0].update(main="yes"))
    yield change("a missing file", "no file", lambda r: r["bounds"][0]["sources"].append("results/f/none.md"))
    yield change("a reference that is not in the table", "unknown reference", lambda r: r["bounds"][0]["sources"].append("nosuchkey"))
    yield change("a wrong line of a Lean file", "does not name", lambda r: r["bounds"][lean]["lean"].update(line=1))
    yield change("a draft called Lean-checked", "does not fit", lambda r: r["bounds"][draft].update(checked="Lean-checked"))
    yield change("an unknown word for the work in Lean", "allowed words", lambda r: r["lean"].update(extent="finished"))
    yield change("checked bounds called partial", "does not fit the bounds", lambda r: r["lean"].update(extent="partly formalized"))
    yield change("a wrong line of a theorem that is no bound", "does not name", lambda r: r["lean"]["theorems"][0].update(line=1))
    yield change("a theorem without its status", "missing", lambda r: r["lean"]["theorems"][0].pop("checked"))
    yield change("another status for a theorem", "allowed words", lambda r: r["lean"]["theorems"][0].update(checked="published"))
    yield change("the theorem of a bound written twice", "stands twice", lambda r: r["lean"]["theorems"].append(
        dict(r["bounds"][lean]["lean"], says="x", assumes="", checked="Lean-checked")))
    yield change("an open point without a source", "empty", lambda r: r["lean"]["open"][0].update(sources=[]))
    yield change("the work in Lean without a writer", "empty", lambda r: r["lean"].update(written_by=" "))

    def no_bound(r):
        r["bounds"] = [b for b in r["bounds"] if "lean" not in b]
    yield change("bounds called checked, and none is", "does not fit the bounds", no_bound)
    yield change("drafts called partial", "does not fit the theorems", lambda r: (no_bound(r), r["lean"].update(
        extent="partly formalized", theorems=[dict(x, checked="draft") for x in r["lean"]["theorems"]])))
    yield change("no theorem and nothing open", "lean.theorems", lambda r: (no_bound(r), r["lean"].update(extent="partly formalized", theorems=[])))
    yield change("work in Lean that only a source names", "lean: missing", lambda r: (no_bound(r), r.pop("lean"), r["bounds"][0]["sources"].append("lean/README.md")))
    yield change("a row that is not on the map", "no row", lambda r: r["bounds"][0].update(at="nosuchrow"))
    yield change("an unknown status", "allowed words", lambda r: r["bounds"][0].update(status="certain"))
    yield change("an unknown kind of problem", "problems[0].kind", lambda r: r["problems"][0].update(kind="odd"))
    yield change("a button out of order", "order", lambda r: r["buttons"].reverse())
    yield change("a button without a line under Related", "no line", lambda r: r.update(related=[x for x in r["related"] if x["code"] != "Q"]))
    yield change("a path of a computer", "private", lambda r: r.update(history_md="From /" + "Users/name/file."))
    yield change("the wrong name of the file", "name of the file", lambda r: r.update(code="Q"))
    yield change("a class without a source or a reason", "complexity.text", lambda r: r["complexity"].update(source=[], text=""))
    yield change("no class and no reason", "complexity.text", lambda r: r["complexity"].update(written=None, text=""))
    yield change("no statement and no reason", "statement_note", lambda r: r.update(statement_md="", statement_status="not available in the sources"))


def run():
    """Returns a line for the report. Raises AssertionError when a bad record passes."""
    sources, texts = build.load_sources()
    made, _ = build.all_pages(None, sources, texts)
    good = json.loads((SITE / "data/principles/f.json").read_text(encoding="utf-8"))
    count = 0
    with tempfile.TemporaryDirectory(prefix="atlas-records-") as folder:
        file = Path(folder).resolve() / "f.json"

        def attempt(record):
            file.write_text(json.dumps(record, ensure_ascii=False), encoding="utf-8")
            build.load_records(sources, made, file.parent)
        attempt(good)
        for name, expected, record in cases(good):
            try:
                attempt(record)
            except SystemExit as stopped:
                if "data/principles/f.json" not in str(stopped) or expected not in str(stopped):
                    raise AssertionError(f"{name}: stopped with {stopped}")
                count += 1
            else:
                # A script address is no link of the program: the text stays and the address goes.
                _, files = build.load_records(sources, made, file.parent)
                if name != "a script address" or "javascript" in json.dumps(files):
                    raise AssertionError(f"{name}: the build accepts it")
        # A variant with a difference that has no mark, and a principle without a record.
        variant = json.loads((SITE / "data/principles/p.json").read_text(encoding="utf-8"))
        other = file.parent / "p.json"
        for text in (variant["statement_md"], variant["statement_md"].replace("x*(x*(x*y))=e", "x*(x*y)=e")):
            file.write_text(json.dumps(good, ensure_ascii=False), encoding="utf-8")
            other.write_text(json.dumps(variant | {"statement_md": text}, ensure_ascii=False), encoding="utf-8")
            try:
                index, _ = build.load_records(sources, made, file.parent)
            except SystemExit as stopped:
                if text == variant["statement_md"] or "without a mark" not in str(stopped):
                    raise AssertionError(f"a difference without a mark: stopped with {stopped}")
                count += 1
            else:
                if text != variant["statement_md"]:
                    raise AssertionError("a difference without a mark: the build accepts it")
        codes = build.principle_codes()
        if len(codes) != 72 or len(set(codes)) != 72:
            raise AssertionError(f"{len(codes)} principles in the data of the map")
        try:
            build.records.complete(index, codes, build.stop)
        except SystemExit as stopped:
            if "no record for" not in str(stopped):
                raise AssertionError(f"a missing record: stopped with {stopped}")
            count += 1
        else:
            raise AssertionError("a missing record: the build accepts it")
    return f"{count} kinds of bad records stop the build"


if __name__ == "__main__":
    print(run())
