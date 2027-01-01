"""Turn the small part of TeX used in the reading pages into MathML, so that no script is needed in the browser.

    mathml(r"\\Sigma_1^0", display=False) -> "<math ...>...</math>"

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
    lfloor="⌊", rfloor="⌋", lceil="⌈", rceil="⌉", langle="⟨", rangle="⟩", prime="′", oplus="⊕", otimes="⊗", div="÷")
OPERATORS["in"] = "∈"
FUNCTIONS = set("max min sup inf lim log exp gcd deg dim ker det limsup liminf sin cos".split())
SPACES = {",": "0.167em", ":": "0.222em", ";": "0.278em", " ": "0.25em", "!": "-0.167em", "quad": "1em", "qquad": "2em"}
STYLES = dict(mathbb="double-struck", mathcal="script", mathscr="script", mathfrak="fraktur", mathbf="bold", mathsf="sans-serif", mathit="italic")
CAPITAL = dict(mathbb="DOUBLE-STRUCK CAPITAL ", mathcal="SCRIPT CAPITAL ", mathscr="SCRIPT CAPITAL ", mathfrak="FRAKTUR CAPITAL ")
MATH_ALPHABET = {"mathbb": "MATHEMATICAL DOUBLE-STRUCK CAPITAL ", "mathcal": "MATHEMATICAL SCRIPT CAPITAL ",
                 "mathscr": "MATHEMATICAL SCRIPT CAPITAL ", "mathfrak": "MATHEMATICAL FRAKTUR CAPITAL ",
                 "mathbf": "MATHEMATICAL BOLD CAPITAL ", "mathsf": "MATHEMATICAL SANS-SERIF CAPITAL "}
IGNORED = {"big", "Big", "bigg", "Bigg", "bigl", "bigr", "Bigl", "Bigr", "left", "right", "displaystyle", "textstyle", "limits", "nolimits"}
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

    def peek(self):
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def next(self):
        token = self.peek()
        self.i += 1
        return token

    def skip(self):
        while self.peek() is not None and self.peek().isspace():
            self.i += 1

    def row(self, end=None):
        """Parse up to the token `end` (or the end of the text); returns a list of elements."""
        out = []
        while True:
            self.skip()
            token = self.peek()
            if token is None:
                if end:
                    raise Unsupported("missing " + end)
                return out
            if token == end:
                self.i += 1
                return out
            if token == "}":
                raise Unsupported("stray }")
            out.append(self.scripts())
            self.skip()
            after = self.peek() or ""
            if token[1:] in FUNCTIONS and (after.isalnum() or after[1:] in LETTERS):  # "max u", not "maxu"
                out.append('<mspace width="0.167em"></mspace>')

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
        if token.isalpha():
            return f"<mi>{html.escape(token)}</mi>"
        if token in "()[]|":
            return f'<mo stretchy="false">{token}</mo>'
        return "<mo>" + html.escape({"-": "−", "*": "∗"}.get(token, token)) + "</mo>"

    def back(self):
        self.i -= 1
        return True

    def command(self, name):
        if name in LETTERS:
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
        if name in ("overline", "bar", "hat", "widehat", "tilde", "vec"):
            mark = {"overline": "¯", "bar": "¯", "hat": "^", "widehat": "^", "tilde": "~", "vec": "→"}[name]
            return f"<mover>{self.group()}<mo>{mark}</mo></mover>"
        if name == "pmod":
            return f'<mrow><mspace width="1em"></mspace><mo>(</mo><mi>mod</mi><mspace width="0.3em"></mspace>{self.group()}<mo>)</mo></mrow>'
        if name == "bmod":
            return "<mo>mod</mo>"
        raise Unsupported("\\" + name)


def wrap(items):
    return items[0] if len(items) == 1 else "<mrow>" + "".join(items) + "</mrow>"


def mathml(tex, display=False):
    source = tex.strip()
    lines = [line for line in re.split(r"\\\\", source) if line.strip()]
    rows = ["".join(Parser(line).row()) for line in lines]
    if not rows:
        raise Unsupported("empty")
    body = f"<mrow>{rows[0]}</mrow>" if len(rows) == 1 else (
        "<mtable>" + "".join(f"<mtr><mtd><mrow>{r}</mrow></mtd></mtr>" for r in rows) + "</mtable>")
    kind = "block" if display else "inline"
    return (f'<math display="{kind}"><semantics>{body}<annotation encoding="application/x-tex">'
            f"{html.escape(source, quote=False)}</annotation></semantics></math>")
