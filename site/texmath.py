"""Turn the small part of TeX used in the reading pages into MathML, so that no script is needed in the browser.

    mathml(r"\\Sigma_1^0", display=False) -> "<math ...>...</math>"

A long formula inside a line becomes several <math> elements, cut after relation signs, commas and words, so that the browser
can break the line there. The number of \\tag{1} is set beside a display formula.

Raises Unsupported for anything it does not know. build.py then shows the TeX source instead of guessing.
Standard library only. Written by Claude (claude-opus-5-6), 31 December 2026.
"""
import html
import re
import unicodedata


class Unsupported(ValueError):
    pass


LETTERS = dict(
    alpha="α", beta="β", gamma="γ", delta="δ", epsilon="ϵ", varepsilon="ε", zeta="ζ", eta="η", theta="θ", iota="ι",
    kappa="κ", lam="λ", mu="μ", nu="ν", xi="ξ", pi="π", rho="ρ", sigma="σ", tau="τ", phi="ϕ", varphi="φ", chi="χ",
    psi="ψ", omega="ω", Gamma="Γ", Delta="Δ", Theta="Θ", Lambda="Λ", Xi="Ξ", Pi="Π", Sigma="Σ", Phi="Φ", Psi="Ψ",
    Omega="Ω", ell="ℓ", aleph="ℵ", beth="ℶ", varnothing="∅", emptyset="∅", infty="∞", bot="⊥", top="⊤")
LETTERS["lambda"] = LETTERS.pop("lam")
OPERATORS = dict(
    le="≤", leq="≤", ge="≥", geq="≥", ne="≠", neq="≠", lt="<", gt=">", ll="≪", gg="≫", subseteq="⊆", subset="⊂",
    supseteq="⊇", supset="⊃", subsetneq="⊊", setminus="∖", cup="∪", cap="∩", bigcup="⋃", bigcap="⋂", times="×",
    cdot="⋅", circ="∘", ast="∗", star="⋆", to="→", rightarrow="→", leftarrow="←", mapsto="↦", Rightarrow="⇒",
    Longrightarrow="⟹", Leftarrow="⇐", Leftrightarrow="⇔", iff="⟺", implies="⟹", leftrightarrow="↔",
    longrightarrow="⟶", hookrightarrow="↪", vdash="⊢", nvdash="⊬", models="⊨", vDash="⊨", nmid="∤", mid="∣",
    parallel="∥", forall="∀", exists="∃", neg="¬", lnot="¬", land="∧", wedge="∧", lor="∨", vee="∨", notin="∉",
    ni="∋", equiv="≡", sim="∼", approx="≈", cong="≅", prec="≺", preceq="⪯", succ="≻", ldots="…", dots="…",
    cdots="⋯", sum="∑", prod="∏", pm="±", colon=":", triangleleft="◁", restriction="↾", upharpoonright="↾",
    triangleright="▷", Longleftrightarrow="⟺", longleftrightarrow="⟷", longmapsto="⟼", succeq="⪰", lbrace="{", rbrace="}",
    lbrack="[", rbrack="]", rightharpoonup="⇀", frown="⌢", smile="⌣", simeq="≃", square="□", Box="□", gets="←", vert="|", lvert="|", rvert="|",
    Vert="∥", bigoplus="⨁", bigotimes="⨂", bigwedge="⋀", bigvee="⋁", supsetneq="⊋", sqsubseteq="⊑", uparrow="↑", downarrow="↓", lfloor="⌊", rfloor="⌋", lceil="⌈", rceil="⌉", langle="⟨", rangle="⟩", prime="′", oplus="⊕", otimes="⊗", div="÷")
OPERATORS["in"] = "∈"
FUNCTIONS = set("max min sup inf lim log exp gcd deg dim ker det limsup liminf sin cos".split())
SPACES = {",": "0.167em", ":": "0.222em", ";": "0.278em", " ": "0.25em", "\n": "0.25em", "\t": "0.25em", "!": "-0.167em", "quad": "1em", "qquad": "2em"}
STYLES = dict(mathbb="double-struck", mathcal="script", mathscr="script", mathfrak="fraktur", mathbf="bold", mathsf="sans-serif", mathit="italic")
CAPITAL = dict(mathbb="DOUBLE-STRUCK CAPITAL ", mathcal="SCRIPT CAPITAL ", mathscr="SCRIPT CAPITAL ", mathfrak="FRAKTUR CAPITAL ")
MATH_ALPHABET = {"mathbb": "MATHEMATICAL DOUBLE-STRUCK CAPITAL ", "mathcal": "MATHEMATICAL SCRIPT CAPITAL ",
                 "mathscr": "MATHEMATICAL SCRIPT CAPITAL ", "mathfrak": "MATHEMATICAL FRAKTUR CAPITAL ",
                 "mathbf": "MATHEMATICAL BOLD CAPITAL ", "mathsf": "MATHEMATICAL SANS-SERIF CAPITAL "}
IGNORED = {"big", "Big", "bigg", "Bigg", "bigl", "bigr", "Bigl", "Bigr", "left", "right", "displaystyle", "textstyle", "limits", "nolimits"}
RELATIONS = set("= < > ≤ ≥ ≠ ≪ ≫ ⊆ ⊂ ⊇ ⊃ ⊊ ⊋ → ← ↦ ⇒ ⟹ ⇐ ⇔ ⟺ ↔ ⟷ ⟶ ⟼ ⊢ ⊬ ⊨ ∈ ∉ ≡ ≢ ∼ ≈ ≅ ≃ ≺ ⪯ ≻ ⪰ , ;".split())
LONG = 14  # an inline formula with more visible characters than this may be cut
SIDE = '<mspace width="0.4em"></mspace>'
TOKEN = re.compile(r"\\[a-zA-Z]+|\\.|\d+(?:\.\d+)?|\s+|.", re.S)


def styled(kind, text):
    """A letter in one of the mathematical alphabets, as its own Unicode character."""
    out = []
    for c in text:
        found = None
        if "A" <= c <= "Z":
            for prefix in (MATH_ALPHABET.get(kind), CAPITAL.get(kind)):
                try:
                    found = prefix and unicodedata.lookup(prefix + c)
                except KeyError:
                    try:
                        found = unicodedata.lookup(prefix.replace("FRAKTUR", "BLACK-LETTER") + c)
                    except KeyError:
                        continue
                if found:
                    break
        out.append(found or c)
    return "".join(out)


class Parser:
    def __init__(self, tex):
        self.tokens = [t for t in TOKEN.findall(tex)]
        self.i = 0
        self.roman = False  # after \\rm, to the end of the group

    def peek(self):
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def next(self):
        token = self.peek()
        self.i += 1
        return token

    def skip(self):
        while self.peek() is not None and self.peek().isspace():
            self.i += 1

    def row(self, end=None, stops=()):
        """Parse up to the token `end` (or the end of the text); returns a list of elements. A token in `stops` is left."""
        roman = self.roman
        try:
            return self.items(end, stops)
        finally:
            self.roman = roman

    def items(self, end, stops):
        out = []
        while True:
            self.skip()
            token = self.peek()
            if token is None:
                if end:
                    raise Unsupported("missing " + end)
                return out
            if token in stops:
                return out
            if token == end:
                self.i += 1
                return out
            if token == "}":
                raise Unsupported("stray }")
            made = self.scripts()
            before = re.search(r"<mo[^>]*>([^<]*)</mo>\Z", out[-1]) if out else None
            if made in ("<mo>−</mo>", "<mo>+</mo>", "<mo>±</mo>") and (not out or before and before[1] not in (")", "]", "}", "|", "⟩", "′", "∗", "⋅", "∅")):
                made = made.replace("<mo>", '<mo form="prefix">')  # a sign, not a difference
            out.append(made)
            self.skip()
            after = self.peek() or ""
            if token[1:] in FUNCTIONS and (after.isalnum() or after[1:] in LETTERS):  # "max u", not "maxu"
                out.append('<mspace width="0.167em"></mspace>')

    def table(self, stops):
        """Rows of cells up to a token in `stops`, which is left. A row is (line above it, cells)."""
        rows, line = [], False
        while True:
            self.skip()
            while self.peek() == "\\hline":
                self.i += 1
                line = True
                self.skip()
            cells = [wrap(self.row(None, ("&", "\\\\", *stops)))]
            while self.peek() == "&":
                self.i += 1
                cells.append(wrap(self.row(None, ("&", "\\\\", *stops))))
            if cells != ["<mrow></mrow>"]:
                rows.append((line, cells))
                line = False
            if self.peek() != "\\\\":
                return rows
            self.i += 1

    def environment(self):
        name = self.raw()
        columns, bars = "", []
        if name in ("array", "aligned", "cases", "pmatrix", "bmatrix", "matrix", "gathered"):
            if name == "array":
                for c in self.raw():
                    if c == "|":
                        bars.append(len(columns))
                    elif c in "lcr":
                        columns += c
                    elif not c.isspace():
                        raise Unsupported("column " + c)
        else:
            raise Unsupported("\\begin{" + name + "}")
        rows = self.table(("\\end",))
        if self.next() != "\\end" or self.raw() != name:
            raise Unsupported("\\end")
        made = ""
        for line, cells in rows:
            made += "<mtr>"
            for n, cell in enumerate(cells):
                side = {"aligned": "rl"[n % 2], "cases": "l", "array": columns[n:n + 1] or "c"}.get(name, "c")
                marks = "cell-" + side + (" bar" if n in bars else "") + (" line" if line else "")
                made += f'<mtd class="{marks}">{cell}</mtd>'
            made += "</mtr>"
        made = f'<mtable class="{name}">{made}</mtable>'
        left, right = {"cases": ("{", ""), "pmatrix": ("(", ")"), "bmatrix": ("[", "]")}.get(name, ("", ""))
        if left:
            made = f'<mrow><mo stretchy="true">{left}</mo>{made}' + (f'<mo stretchy="true">{right}</mo>' if right else "") + "</mrow>"
        return made

    def group(self):
        """The argument of a command or script: a braced row or one atom."""
        self.skip()
        if self.peek() is None:
            raise Unsupported("missing argument")
        if self.peek() == "{":
            self.i += 1
            return wrap(self.row("}"))
        return self.atom()

    def raw(self):
        """The text of a braced argument, for names and words."""
        self.skip()
        token = self.next()
        if token and token.isalnum():
            return token
        if token != "{":
            raise Unsupported("expected {")
        out = ""
        while (token := self.next()) != "}":
            if token is None or token == "{" or (token.startswith("\\") and token not in ("\\_", "\\ ", "\\-", "\\&")):
                raise Unsupported("markup inside a name")
            out += token.replace("\\", "") if token != "\\-" else ""
        return out

    def raw_letter(self):
        """One letter, Latin or Greek, in bold."""
        braced = self.peek() == "{"
        token = self.next() if not braced else (self.next(), self.skip(), self.next())[2]
        letter = LETTERS.get((token or "")[1:], token or "")
        if braced:
            self.skip()
            if self.next() != "}":
                raise Unsupported("\\boldsymbol")
        plain = unicodedata.name(letter, "") if len(letter) == 1 else ""
        found = re.fullmatch(r"(?:GREEK|LATIN) (CAPITAL|SMALL) LETTER (\w+)", plain)
        if not found:
            raise Unsupported("\\boldsymbol")
        return unicodedata.lookup(f"MATHEMATICAL BOLD {found[1]} {found[2]}")

    def scripts(self):
        base = self.atom()
        sub = sup = None
        primes = 0
        while True:
            self.skip()
            token = self.peek()
            if token == "'":
                primes += 1
                self.i += 1
            elif token == "_" and sub is None:
                self.i += 1
                sub = self.group()
            elif token == "^" and sup is None:
                self.i += 1
                sup = self.group()
            else:
                break
        if primes:
            mark = "<mo>" + "′" * primes + "</mo>"
            sup = mark if sup is None else f"<mrow>{mark}{sup}</mrow>"
        if sub and sup:
            return f"<msubsup>{base}{sub}{sup}</msubsup>"
        if sub:
            return f"<msub>{base}{sub}</msub>"
        if sup:
            return f"<msup>{base}{sup}</msup>"
        return base

    def atom(self):
        self.skip()
        token = self.next()
        if token is None:
            raise Unsupported("nothing to set")
        if token == "{":
            return wrap(self.row("}"))
        if token[0].isdigit():
            return f"<mn>{token}</mn>"
        if token.startswith("\\"):
            return self.command(token[1:])
        if token in "^_":
            return "<mrow></mrow>" if self.back() else ""
        if token in "&#%$~":
            raise Unsupported(token)
        if token.isalpha() and self.roman:
            while (self.peek() or "").isalpha():
                token += self.next()
            return f'<mi mathvariant="normal">{html.escape(token)}</mi>'
        if token.isalpha():
            return f"<mi>{html.escape(token)}</mi>"
        if token == "|":
            return '<mo stretchy="false" lspace="0" rspace="0">|</mo>'
        if token in "()[]":
            return f'<mo stretchy="false">{token}</mo>'
        return "<mo>" + html.escape({"-": "−", "*": "∗"}.get(token, token)) + "</mo>"

    def back(self):
        self.i -= 1
        return True

    def command(self, name):
        if name in LETTERS:
            if name[0].isupper():  # capitals stand upright in print: Σ₁, Π₁
                return f'<mi mathvariant="normal">{LETTERS[name]}</mi>'
            return f"<mi>{LETTERS[name]}</mi>"
        if name in OPERATORS:
            return "<mo>" + html.escape(OPERATORS[name]) + "</mo>"
        if name in FUNCTIONS:
            return f"<mi>{name}</mi>"
        if name in SPACES:
            return f'<mspace width="{SPACES[name]}"></mspace>'
        if name in "{}":
            return f'<mo stretchy="false">{name}</mo>'
        if name == "|":
            return '<mo stretchy="false">∥</mo>'
        if name in ("_", "%", "&", "#", "$"):
            return "<mo>" + html.escape(name) + "</mo>"
        if name == "rm":
            self.roman = True
            self.skip()
            return self.atom() if self.peek() not in (None, "}") else "<mrow></mrow>"
        if name == "begin":
            return self.environment()
        if name == "boxed":
            return f'<mrow class="boxed">{self.group()}</mrow>'
        if name == "not":
            made = self.atom()
            sign = re.fullmatch(r"<mo>(.)</mo>", html.unescape(made))
            joined = unicodedata.normalize("NFC", sign[1] + "\u0338") if sign else ""
            if len(joined) != 1:
                raise Unsupported("\\not")
            return f"<mo>{joined}</mo>"
        if name in ("mathrel", "mathord", "mathbin", "mathop"):
            return self.group()
        if name == "xrightarrow":
            return f'<mover><mo stretchy="true">→</mo><mrow>{SIDE}{self.group()}{SIDE}</mrow></mover>'
        if name == "boldsymbol":
            self.skip()
            inner = self.raw_letter()
            return f"<mi>{inner}</mi>"
        if name in IGNORED:
            self.skip()
            if self.peek() == ".":
                self.i += 1
                return "<mrow></mrow>"
            return self.atom() if self.peek() is not None else "<mrow></mrow>"
        if name in ("mathrm", "operatorname", "mathsf", "textrm"):
            return '<mi mathvariant="normal">' + html.escape(self.raw()) + "</mi>"
        if name in ("text", "mbox", "textit"):
            return "<mtext>" + html.escape(self.raw().replace(" ", "\u00a0")) + "</mtext>"
        if name in STYLES:
            return "<mi>" + html.escape(styled(name, self.raw())) + "</mi>"
        if name in ("frac", "tfrac", "dfrac"):
            return f"<mfrac>{self.group()}{self.group()}</mfrac>"
        if name == "binom":
            return f'<mrow><mo>(</mo><mfrac linethickness="0">{self.group()}{self.group()}</mfrac><mo>)</mo></mrow>'
        if name == "sqrt":
            return f"<msqrt>{self.group()}</msqrt>"
        if name == "overline":  # a line over the whole group. Browsers do not stretch the sign ¯
            return f'<mrow class="overlined">{self.group()}</mrow>'
        if name in ("bar", "hat", "widehat", "tilde", "vec"):
            mark = {"bar": "¯", "hat": "^", "widehat": "^", "tilde": "~", "vec": "→"}[name]
            return f"<mover>{self.group()}<mo>{mark}</mo></mover>"
        if name == "pmod":
            return f'<mrow><mspace width="1em"></mspace><mo>(</mo><mi>mod</mi><mspace width="0.3em"></mspace>{self.group()}<mo>)</mo></mrow>'
        if name == "bmod":
            return "<mo>mod</mo>"
        raise Unsupported("\\" + name)


def wrap(items):
    return items[0] if len(items) == 1 else "<mrow>" + "".join(items) + "</mrow>"


def visible(made):
    return len(html.unescape(re.sub(r"<[^>]*>", "", made)))


def pieces(items):
    """The elements of a long inline formula in parts that may stand on different lines. Nothing inside brackets is cut."""
    out, part, depth = [], [], 0
    words = []
    for item in items:  # words in a formula are set one by one
        text = re.fullmatch(r"<mtext>(.*)</mtext>", item)
        words += [f"<mtext>{w}</mtext>" for w in re.findall("[^\u00a0]*\u00a0|[^\u00a0]+", text[1])] if text else [item]
    for item in words:
        part.append(item)
        if item.endswith("\u00a0</mtext>"):
            out.append(part)
            part = []
            continue
        sign = re.fullmatch(r"<mo[^>]*>(.*)</mo>", item)
        sign = html.unescape(sign[1]) if sign else ""
        mark = re.match(r"(?:<msub>|<msup>|<msubsup>)?<mo[^>]*>([^<]*)</mo>", item)  # a bracket may carry an index
        mark = mark[1] if mark else ""
        depth += (mark in ("(", "[", "{", "⟨")) - (mark in (")", "]", "}", "⟩"))
        if sign in RELATIONS and depth <= 0 and visible("".join(part)) > 3:
            out.append(part)
            part = []
    if out and (not part or visible("".join(part)) < 2):
        out[-1] += part
    elif part:
        out.append(part)
    return out


def alone(items):
    """A sign that stands for itself, as in "the order <" or "(A, *)", gets no space around it."""
    sign = re.compile(r"(<msup>)?<mo>(?:&\w+;|[^<(),;:.&]+)</mo>(?(1)<mo>[^<]*</mo></msup>)")  # also with a star, as in "<^*"
    before, after = (re.compile(f"<mo[^>]*>[{marks}]</mo>") for marks in ("(,;", "),;"))
    return [item.replace("<mo>", '<mo lspace="0" rspace="0">', 1) if sign.fullmatch(item)
            and (n == 0 or before.fullmatch(items[n - 1])) and (n == len(items) - 1 or after.fullmatch(items[n + 1])) else item for n, item in enumerate(items)]


def mathml(tex, display=False):
    source = tex.strip()
    tags = re.findall(r"\\tag\{([^{}]*)\}", source)
    if len(tags) > 1 or tags and not display:
        raise Unsupported("\\tag")
    parser = Parser(re.sub(r"\\tag\{[^{}]*\}", "", source).strip())
    note = f'<annotation encoding="application/x-tex">{html.escape(source, quote=False)}</annotation>'
    if not display and "\\\\" not in parser.tokens:
        items = alone(parser.row())
        if not items:
            raise Unsupported("empty")
        parts = pieces(items) if visible("".join(items)) > LONG else [items]
        return "".join(f'<math display="inline"><semantics><mrow>{"".join(p)}</mrow>{note if n == 0 else ""}</semantics></math>'
                       for n, p in enumerate(parts))
    rows = parser.table(())
    if parser.peek() is not None or any(len(cells) > 1 for _, cells in rows):
        raise Unsupported("&")
    rows = [cells[0] for _, cells in rows]
    if not rows:
        raise Unsupported("empty")
    body = f"<mrow>{rows[0]}</mrow>" if len(rows) == 1 else (
        "<mtable>" + "".join(f"<mtr><mtd><mrow>{r}</mrow></mtd></mtr>" for r in rows) + "</mtable>")
    made = f'<math display="{"block" if display else "inline"}"><semantics>{body}{note}</semantics></math>'
    return made + (f'<span class="tag">({html.escape(tags[0])})</span>' if tags else "")
