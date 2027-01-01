"""LaTeX on the site: the files of KaTeX are the ones that were checked, and nothing but plain MathML comes out. Used by run.py.

Written by Claude (claude-opus-5-6), 1 January 2027.
"""
import re
import sys
from pathlib import Path

SITE = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(SITE), str(SITE.parent / "tools")]
import build  # noqa: E402
import latex  # noqa: E402

# Each of these has to be refused, or to come out without the thing it asks for.
REFUSED = [r"\href{https://example.org}{x}", r"\url{https://example.org}", r"\includegraphics{x.png}", r"\htmlStyle{color: red}{x}", r"\htmlClass{a}{x}",
           r"\htmlId{a}{x}", r"\htmlData{a=b}{x}", r"\color{red}x", r"\textcolor{red}{x}", r"\colorbox{red}{x}", r"\cancel{x}", r"\nosuchcommand", r"\frac{1}",
           r"\def\a{\a\a}\a", r"\begin{equation}x\end{equation}", r"x\tag{1}"]
# TeX -> what has to stand in the result.
MADE = [(r"\kappa_0^{<\omega}", "<msubsup><mi>κ</mi><mn>0</mn>"), ("f''(x)", "<mo>′′</mo>"), (r"\mathrm{ZFC}", ">ZFC</mi>"), (r"\mathbb N", "<mi>ℕ</mi>"),
        (r"\mathcal P", "<mi>𝒫</mi>"), (r"\max u", '<mi>max</mi><mspace width="0.167em"></mspace><mi>u</mi>'), (r"|x|", '<mo stretchy="false" lspace="0" rspace="0">|</mo>'),
        (r"a=-1", '<mo form="prefix">−</mo>'), (r"\overline{xy}", 'class="overlined"'), (r"\text{for all }x", "<mtext>for\u00a0all\u00a0</mtext>"), ("x<y", "<mo>&lt;</mo>"),
        (r"\text{<script>}", "&lt;script&gt;")]
ALLOWED = re.compile(r'<(/?)(\w+)((?: [a-z]+="[^"<>]*")*)>')


def run():
    """Returns a line for the report. Raises AssertionError."""
    def check(good, message):
        if not good:
            raise AssertionError("formulas: " + message)
    files = latex.verify()
    for tex in REFUSED:
        try:
            made = latex.by_katex(tex, False)
        except latex.Unsupported:
            continue
        check(False, f"{tex} gives {made}")
    for tex, wanted in MADE:
        made = latex.by_katex(tex, False)
        check(wanted in made, f"{tex} gives {made}")
        for _, tag, given in ALLOWED.findall(made):
            check(tag in build.Checked.TAGS, f"{tex}: <{tag}>")
            check(set(re.findall(r" ([a-z]+)=", given)) <= build.Checked.ATTRS, f"{tex}: {given}")
        check("<" not in ALLOWED.sub("", made), f"{tex} leaves a tag: {made}")
    # The four ways to write a formula, and the places where a dollar sign or a bracket is none.
    page, _, unknown, _ = build.typeset("test", "", "$a$ and \\(b\\), \\[c\\]\n\n$$d\n=e$$\n\nIt costs \\$5, `$f$` and `\\(g\\)`.\n", lambda path: None)
    check(page.count("<math") == 4 and page.count('display="block"') == 2 and not unknown, "delimiters: " + page)
    check("$5" in page and "<code>$f$</code>" in page and "<code>\\(g\\)</code>" in page, "delimiters in code: " + page)
    tree = build.with_formulas("It proves $x$, and no more.")
    check(tree[0] == "It proves " and tree[1][:2] == ["span", {"class": "closed"}] and tree[1][2][0] == "math" and tree[1][3:] == [","] and tree[2] == " and no more.", f"news: {tree}")
    check(build.with_formulas("It costs \\$5.") is None, "news without a formula")
    return f"KaTeX: {files} files as in SHA256SUMS, {len(REFUSED)} formulas refused, {len(MADE)} compared, 4 kinds of delimiters"


if __name__ == "__main__":
    print(run())
