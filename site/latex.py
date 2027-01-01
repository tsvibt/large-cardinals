"""Typeset LaTeX as MathML while the site is built, with KaTeX (vendor/katex). No script runs in the visitor's browser.

    mathml(r"\\Sigma_1^0", display=False) -> "<math ...>...</math>"

KaTeX runs in one child process for each build: deno without any permission, or node with its permission model if there is no deno.
What it returns is not copied into a page. It is read as XML, and only the elements and attributes named here are written
out again, so a style attribute, a script, a link or a color cannot pass. On the way the output is fitted to browsers, which know
only the core of MathML: letters of other alphabets become characters of their own, table cells and lines get classes, and
a long formula inside a line is cut where the line may break (texmath.pieces).

A formula that KaTeX or this file refuses goes to the older converter texmath.py. If that refuses it too, Unsupported is
raised and build.py shows the source. `counts` and `refused` say how often. Written by Claude (claude-opus-5-6), 1 January 2027.
"""
import atexit
import hashlib
import html
import json
import re
import shutil
import subprocess
import unicodedata
import xml.etree.ElementTree as ET
from pathlib import Path

import texmath
from texmath import Unsupported

HERE = Path(__file__).resolve().parent
VENDOR = HERE / "vendor/katex"
# $$...$$ and \[...\] on lines of their own, $...$ and \(...\) inside a line. Groups 1 and 2 are display formulas.
FORMULA = re.compile(r"\$\$(.+?)\$\$|(?<!\\)\\\[(.+?)\\\]|(?<![\\\w])\$([^$\n]+?)\$|(?<!\\)\\\((.+?)\\\)", re.S)

counts = {"KaTeX": 0, "older converter": 0, "shown as TeX": 0}
refused = {}  # formula -> why KaTeX did not set it


def parts(match):
    """(TeX, whether it is a display formula) for a match of FORMULA."""
    a, b, c, d = match.groups()
    return (a if a is not None else b, True) if a is not None or b is not None else (c if c is not None else d, False)


# ---- the child process -----------------------------------------------------------------------------------------------

def verify():
    """Stop unless vendor/katex holds exactly the files of SHA256SUMS, with those sums. Returns their number."""
    wanted = {name: digest for digest, name in (line.split("  ", 1) for line in (VENDOR / "SHA256SUMS").read_text().splitlines())}
    there = {p.relative_to(VENDOR).as_posix() for p in VENDOR.rglob("*") if p.is_symlink() or not p.is_dir()} - {"SHA256SUMS"}
    wrong = sorted(there ^ set(wanted)) + [name for name in sorted(there & set(wanted))
                                          if (VENDOR / name).is_symlink() or hashlib.sha256((VENDOR / name).read_bytes()).hexdigest() != wanted[name]]
    if wrong:
        raise SystemExit("site/vendor/katex does not agree with its SHA256SUMS: " + ", ".join(wrong))
    return len(wanted)


child = None


def start():
    verify()
    if shutil.which("deno"):
        command = ["deno", "run", "--quiet", "--no-config", "--no-lock", "--cached-only", "--no-prompt"]
    elif shutil.which("node"):
        command = ["node", "--permission", f"--allow-fs-read={HERE / 'latex.mjs'}", f"--allow-fs-read={VENDOR}"]
    else:
        raise SystemExit("site/latex.py: KaTeX needs deno or node, and neither is installed")
    made = subprocess.Popen(command + [str(HERE / "latex.mjs")], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, encoding="utf-8")
    atexit.register(lambda: (made.stdin.close(), made.wait(10)))
    return made


def katex(tex, display):
    global child
    child = child or start()
    try:
        child.stdin.write(json.dumps([tex, display]) + "\n")
        child.stdin.flush()
        line = child.stdout.readline()
    except BrokenPipeError:
        line = ""
    if not line:
        raise SystemExit("site/latex.py: the program that runs KaTeX stopped")
    answer = json.loads(line)
    if "error" in answer:
        raise Unsupported(answer["error"])
    return answer["made"]


# ---- from KaTeX's MathML to ours -------------------------------------------------------------------------------------

INVISIBLE = dict.fromkeys(map(ord, "\u2061\u2062\u2063\u2064"))
# KaTeX writes a space as characters; an invisible U+2063 behind them makes it negative.
WIDTHS = {"\u200a": "0.056em", "\u2009": "0.167em", "\u2005": "0.222em", "\u205f": "0.222em", "\u2005\u200a": "0.278em", "\u00a0": "0.25em",
          "\u200a\u2063": "-0.056em", "\u2009\u2063": "-0.167em", "\u205f\u2063": "-0.222em", "\u2005\u2063": "-0.278em"}
ALPHABETS = {"double-struck": "DOUBLE-STRUCK", "script": "SCRIPT", "fraktur": "FRAKTUR", "bold": "BOLD", "bold-italic": "BOLD ITALIC"}
SET_AS = {"sans-serif": "sans", "monospace": "mono", "bold": "bold", "italic": "italic"}  # classes of math.css
# What may stand in the output, besides what the functions below write themselves.
KEPT = dict(mrow=(), mi=(), mn=(), mtext=(), mo=("stretchy", "minsize", "maxsize", "lspace", "rspace"), msub=(), msup=(), msubsup=(), munder=(), mover=(),
            munderover=(), mfrac=("linethickness",), msqrt=(), mroot=(), mphantom=(), mspace=("width",), mstyle=("scriptlevel", "displaystyle"))
# Attributes of KaTeX that only say what the browser finds out itself, or that are dealt with by hand.
DROPPED = {"xmlns", "separator", "accent", "accentunder", "fence", "mathvariant", "rowspacing", "columnspacing", "columnalign", "columnlines", "display"}
VALUE = re.compile(r"-?[\d.]+(?:em|ex|px)?\Z|true\Z|false\Z")
LETTERLIKE = ("mi", "mn", "name", "msqrt", "mfrac")
MARKS = {"ˉ": "¯", "⃗": "→"}  # for the bar and the arrow over a letter: the second of each pair is in more fonts
LARGER = {"◃": "◁", "▹": "▷"}  # the triangles as the other texts of the site write them
CLOSING = set(")]}|∥⟩⌋⌉′!∗⋅∅…")


def letter(c, style):
    """One letter or digit in another mathematical alphabet, as its own Unicode character."""
    found = re.fullmatch(r"(?:(GREEK|LATIN) )?(CAPITAL|SMALL|DIGIT)(?: LETTER)? (\w+)", unicodedata.name(c, ""))
    if not found:
        return c
    name = f"{ALPHABETS[style]} {found[2]} {found[3]}"
    for whole in ("MATHEMATICAL " + name, name, name.replace("FRAKTUR", "BLACK-LETTER")):
        try:
            return unicodedata.lookup(whole)
        except KeyError:
            pass
    return c


def sign(node):
    """The characters of an operator, or an empty text."""
    return "".join(node[2:]) if node[0] == "mo" else ""


def core(node):
    """What an index or a mark is attached to."""
    while node[0] in ("msub", "msup", "msubsup", "munder", "mover", "munderover"):
        node = node[2]
    return node


def words(node):
    return node if isinstance(node, str) else "".join(words(x) for x in node[2:])


def row(nodes):
    """Tidy the neighbours in a row: spaces beside names such as max, signs in front of a term, primes, upright words."""
    named = []
    for node in nodes:
        if node[0] != "apply":
            named.append(node)
        elif named:  # the invisible sign after the name of a function
            named[-1][0] = "name"
    out = []
    for node in named:
        before, mark = out[-1] if out else None, sign(node)
        if before and mark == "′" and set(sign(before)) == {"′"}:
            before.append(mark)
            continue
        if before and before[0] == "mi" and node[0] in ("mi", "mn") and upright(before) and upright(node) and node[1].get("class") == before[1].get("class"):
            before[2] += node[2]
            continue
        if mark == ":" and node[1].get("rspace") == "0em" and before and before[0] == "mspace" and before[1]["width"].startswith("-"):
            del out[-2:]  # \colon in TeX: a small space and a larger one backwards, which browsers do not know
        if mark in ("−", "+", "±", "∓") and not node[1] and (not before or sign(before) and sign(before)[-1] not in CLOSING):
            node[1]["form"] = "prefix"  # a sign, not a difference
        if before:
            left, right = core(before), core(node)
            if left[0] == "name" and right[0] in LETTERLIKE or right[0] == "name" and (left[0] in LETTERLIKE or sign(left) in (")", "]", "!")):
                out.append(["mspace", {"width": "0.167em"}])
        out.append(node)
    return out


def upright(node):
    """Letters set as a word, such as ZFC."""
    text = node[2] if len(node) == 3 else ""
    return bool(re.fullmatch(r"[A-Za-z0-9_]+", text)) and (node[0] == "mn" or node[1].get("mathvariant") == "normal" or "class" in node[1] or len(text) > 1)


def grouped(nodes):
    return nodes[0] if len(nodes) == 1 else ["mrow", {}, *nodes]


def children(element):
    made = []
    for child in element:
        new = convert(child)
        if new is not None:
            made.append(new)
    return made


def convert(element):
    """One element of KaTeX as a nested list [tag, attributes, ...content], or None when nothing is to be seen."""
    tag, given, text = element.tag.rsplit("}", 1)[-1], dict(element.attrib), element.text or ""
    style = given.get("mathvariant")
    if tag == "mtable":
        return table(element)
    if tag == "menclose" and given == {"notation": "box"}:
        return ["mrow", {"class": "boxed"}, *row(children(element))]
    if tag == "mpadded" and given == {"width": "+0.6em", "lspace": "0.3em"}:  # around the text over an arrow
        side = ["mspace", {"width": "0.4em"}]
        return ["mrow", {}, side, *row(children(element)), side]
    if tag == "mspace" and given.get("linebreak") == "newline":
        return ["newline", {}]
    if tag == "mspace" and not given:
        return None  # a place where the line may not break
    if tag not in KEPT:
        raise Unsupported(f"<{tag}> in the output of KaTeX")
    for key, value in given.items():
        if key not in DROPPED and (key not in KEPT[tag] or not VALUE.match(value)):
            raise Unsupported(f"{key}={value!r} on <{tag}> in the output of KaTeX")
    made = {key: value for key, value in given.items() if key in KEPT[tag]}
    if tag in ("mi", "mn", "mo", "mtext"):
        if len(element):
            if any(len(x) == 0 and not x.tag.endswith(("}mi", "}mn", "}mtext")) or len(x) and not x.tag.endswith("}mrow") for x in list(element.iter())[1:]):
                return grouped(row(children(element)))  # \stackrel and the like: the sign inside keeps its own space
            text = "".join(element.itertext())  # \bmod is an operator made of letters
        if tag == "mo" and text == "\u2061":
            return ["apply", {}]
        if tag == "mtext" and text in WIDTHS:
            return ["mspace", {"width": WIDTHS[text]}]
        text = unicodedata.normalize("NFC", text.translate(INVISIBLE))
        if tag == "mtext":
            text = text.replace(" ", "\u00a0")  # a plain space at the end of an element is not shown
        if not text:
            return None
        if text in "∣∥" and (tag == "mi" or "fence" in given or given.get("stretchy") == "false"):  # a bar, not the sign for "divides"
            return ["mo", {"stretchy": "false"} | made | ({"stretchy": "true"} if given.get("fence") == "true" else {}) | {"lspace": "0", "rspace": "0"}, {"∣": "|"}.get(text, text)]
        text = LARGER.get(text, text)
        if given.get("fence") == "true":
            made["stretchy"] = "true"
        if style == "normal" and tag == "mi" and not (text.isascii() and len(text) > 1):
            made["mathvariant"] = "normal"
        elif style in ALPHABETS and tag != "mtext":
            text = "".join(letter(c, style) for c in text)
        elif style in SET_AS:
            made["class"] = SET_AS[style]
            if tag == "mi":
                made["mathvariant"] = "normal"
        elif style not in (None, "normal"):
            raise Unsupported("the alphabet " + style)
        return [tag, made, text]
    inside = children(element)
    if tag in ("mrow", "mstyle", "msqrt", "mphantom"):
        inside = row(inside)
        if any(x[0] == "newline" for x in inside):
            raise Unsupported("a line break inside a group")
        if len(inside) == 1 and (tag == "mrow" or tag == inside[0][0] == "mstyle"):
            return inside[0]
        return [tag, made, *inside]
    if tag == "mspace":
        return [tag, made]
    if len(inside) != {"msubsup": 3, "munderover": 3}.get(tag, 2):  # an empty part still has its place
        inside = [convert(child) or ["mrow", {}] for child in element]
    if tag in ("mover", "munder") and sign(inside[1]) == "‾":  # browsers do not stretch the line over a group
        return ["mrow", {"class": "overlined" if tag == "mover" else "underlined"}, inside[0]]
    if tag == "mover" and sign(inside[1]) in MARKS:
        inside[1][2] = MARKS[sign(inside[1])]
    return [tag, made, *inside]


def table(element):
    given = element.attrib
    if set(given) - DROPPED:
        raise Unsupported("a table with " + ", ".join(sorted(set(given) - DROPPED)))
    sides, lines = given.get("columnalign", "").split(), given.get("columnlines", "").split()
    made = ["mtable", {"class": "array"} if "columnlines" in given or given.get("rowspacing") == "0.16em" and given.get("columnspacing") == "1em" else {}]
    for line in element:
        cells = []
        for n, cell in enumerate(line):
            if cell.attrib:
                raise Unsupported("a numbered formula. Write its number with \\tag")
            inside = children(cell)
            if len(inside) == 1 and inside[0][0] == "mstyle" and inside[0][1] == {"scriptlevel": "0", "displaystyle": "false"}:
                inside = inside[0][2:]  # what holds in a cell anyway
            marks = "cell-" + (sides[n][0] if n < len(sides) else "c") + (" bar" if n and n <= len(lines) and lines[n - 1] == "solid" else "")
            cells.append(["mtd", {"class": marks}, *inside])
        made.append(["mtr", {}, *cells])
    return made


def write(node):
    if isinstance(node, str):
        return html.escape(node, quote=False)
    tag, given, *inside = node
    if tag == "name":
        tag = "mi" if isinstance(inside[0], str) else "mrow"
    return f"<{tag}" + "".join(f' {k}="{html.escape(v)}"' for k, v in given.items()) + ">" + "".join(map(write, inside)) + f"</{tag}>"


def by_katex(source, display):
    tags = re.findall(r"\\tag\{([^{}]*)\}", source)
    if len(tags) > 1 or tags and not display:
        raise Unsupported("\\tag")
    made = katex(re.sub(r"\\tag\{[^{}]*\}", "", source).strip(), display)
    found = re.fullmatch(r'<span class="katex">(<math.*</math>)</span>', made, re.S)
    if not found:
        raise Unsupported("an unexpected frame around the formula")
    top = ET.fromstring(found[1])[0]
    top.remove(top[-1])  # the annotation. Ours has the source as it was written
    items = row(children(top[0] if len(top) == 1 and top[0].tag == top.tag.replace("semantics", "mrow") else top))
    if not items:
        raise Unsupported("empty")
    note = f'<annotation encoding="application/x-tex">{html.escape(source, quote=False)}</annotation>'
    lines = [[]]
    for item in items:
        if item[0] == "newline":
            lines.append([])
        else:
            lines[-1].append(item)
    if len(lines) > 1:
        body = write(["mtable", {}, *(["mtr", {}, ["mtd", {}, ["mrow", {}, *row(line)]]] for line in lines if line)])
    elif display:
        body = write(["mrow", {}, *items])
    else:
        written = texmath.alone([write(item) for item in items])
        cut = texmath.pieces(written) if texmath.visible("".join(written)) > texmath.LONG else [written]
        return "".join(f'<math display="inline"><semantics><mrow>{"".join(p)}</mrow>{note if n == 0 else ""}</semantics></math>' for n, p in enumerate(cut))
    return (f'<math display="{"block" if display else "inline"}"><semantics>{body}{note}</semantics></math>'
            + (f'<span class="tag">({html.escape(tags[0])})</span>' if tags else ""))


known = {}


def mathml(tex, display=False):
    source = tex.strip()
    if (source, display) not in known:
        try:
            known[source, display] = ("KaTeX", by_katex(source, display))
        except Unsupported as error:
            refused[source] = str(error)
            try:
                known[source, display] = ("older converter", texmath.mathml(source, display))
            except Unsupported as second:
                known[source, display] = ("shown as TeX", f"{error}; {second}")
    how, made = known[source, display]
    counts[how] += 1
    if how == "shown as TeX":
        raise Unsupported(made)
    return made
