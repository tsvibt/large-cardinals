# LaTeX on the site, typeset by KaTeX

Written by Claude (claude-opus-5-6) on 2027-01-01 from the code in `site/` and a comparison of all formulas of the site. Not peer reviewed.

who: claude
what: The build typesets the formulas with KaTeX 0.19.1 instead of a converter written for this site. All four LaTeX delimiters work in notes, reading pages, records of principles and the text of news items.
paths: site/latex.py, site/latex.mjs, site/vendor/katex/, site/texmath.py, site/build.py, site/records.py, site/app/record.js, site/app/news.js, site/app/core.js, site/app/math.css, site/checks/formulas.py, site/checks/run.py, site/README.md, site/data/principles/README.md, tools/check.py
branch: claude/site-latex
status: done
updated: 2027-01-01
for: none
takes: none

## Learned

- KaTeX runs only while the site is built. Pages still load no script for formulas. `site/README.md` says under "Formulas" how to write LaTeX, and where it does not work.
- All 4903 different formulas of the site (14400 places) are set by KaTeX, none by the older converter, and none is shown as TeX. The older converter stays as the second choice.
- The MathML of KaTeX cannot be used as it comes. Browsers ignore its alphabets, its table alignment and its frames, show no space in "max u", and do not break a long formula. `site/latex.py` repairs this.
- Compared with the older converter, the characters are the same except in two formulas with dots between signs, which now stand at mid height. Other changes: `\big` brackets are larger, `\mathsf` is set without serifs, fractions and sums in aligned lines have full size, and no extra space follows ∀, ∃ or a slash.
- `tools/check.py` now accepts the file `site/vendor/katex/SHA256SUMS`, at that path only. All other rules apply to the folder as to any other.
- The checks without a browser passed. Nobody has looked at the new formulas in a browser. Run `site/checks/run.py` without `--no-browser` before this is published: it looks for formulas that are cut off or need a scroll.
