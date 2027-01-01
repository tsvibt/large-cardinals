> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-forests-and-tree-colors, commit 06de7bb6ba94, path jobs/2026-12-31-dd-forests-and-tree-colors/Checks.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6; two reports) for the width-four example in the first section, which refutes keeping that particular coloring. The printed output of check.py stays draft: neither reader ran the script. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-dd-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-dd-equivalent-forms-summary.md), for that claim only.

# Checks and a failure one level down

Run `python3 check.py` with assertions enabled. Python 3 standard library only.

## A concrete distinction between witnesses

Use the 14 width-four masks other than $0111$ and $1011$. For every ordered pair take the legal DD answer of least integer value, giving the **leftmost** bit weight one. Make one exception, choosing $0011$ for $(1010,0110)$. The script checks completeness and all $14^3$ instances of root color distributivity. Evaluate the one-letter trees using this multiplication with $g=0110$, and use the first moved point as color.

Put $x=gg$, $y=g(gg)$, $z=g$. The values of $x,y$ are $1010,1100$. Then

| Expression | Mask | Color |
|---|---|---|
| $u=x(yz)$ | $0010$ | 0 |
| $v=(xy)(xz)$ | $0011$ | 0 |
| $u x$ | $1111$ | 4 |
| $v x$ | $1110$ | 3 |

So the same rewrite one level down the left edge can even change an ordinary color to the last color. All right-edge rewrites preserve color at every depth by the DD square and prefix congruence. A separate example at width five survives three passes before extinction, and also distinguishes the same two contexts.

This **does not** separate DD from LT or even the existence assertions at these two widths. The classical table itself supplies a fully contextual coloring with the corresponding palette and survival. The example rules out keeping this particular coloring unchanged.

## What was checked

* Each ordered triple of masks through width 6 was compared with its forest test, including candidates that fail.
* On two points all nonempty families of self-maps were inspected. On three points all families of maps with stationary orbits were inspected. After testing nestedness and the lifting property, the inverse-image construction was checked on every passing family, including every possible choice of a member for restriction.
* In classical tables through level 6 the script tested distributivity, valuation behavior and the DD squares. At level 5 it checked closure under composition, the idempotents, the simultaneous right-multiplication fixed-set test, exact recovery from the forest construction and the root color law.
* These are finite checks. They do not prove the universal reductions, PA formalizability or any independence claim.

### Output

~~~text
all mask triple comparisons, widths 1..6: 299592
maps/points, families, nested, passing: 4 2 15 11 5
maps/points, families, nested, passing: 16 3 65535 313 25
level, first row period, visible masks: 1 1 2
level, first row period, visible masks: 2 2 4
level, first row period, visible masks: 3 4 8
level, first row period, visible masks: 4 4 14
level, first row period, visible masks: 5 8 26
level, first row period, visible masks: 6 8 42
level 5 complete pairs, simultaneous and color triples: 676 17576
generated, distinct left comb values: 26 16
left-edge failure, cost, (x,y,z), comb index, root, appended colors: (16, ('(gg)', '(g(gg))', 'g'), 2, 0, 5, 3)
width 4 root triple tests, appended colors: 2744 4 3
~~~
