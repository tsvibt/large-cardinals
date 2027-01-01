# Summary of two reports: other forms of Delayed Deletion, left-edge colors, and a refuted coloring

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-dd-equivalent-forms-a.md), [report b](2026-12-31-claude-dd-equivalent-forms-b.md) and the argument they read, at commit c18ea3377fb6. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: Over PA, Delayed Deletion (DD) is equivalent to its forest, tree-color and finite monoid forms. With the rewrite tested along the left edge, or everywhere, the tree form is equivalent to the Laver period statement (LT). One particular width-four coloring passes the tests at the root and fails one level down the left edge.
verdict: holds as written

No error and no gap stands. Six minor points stand. They ask for added or changed sentences, not for a changed argument.

PA is Peano arithmetic. LT says that the first rows of the classical Laver tables have unbounded periods.

The argument is in five files: [overview and forests](../results/delayed-deletion/forests-and-tree-colors/README.md), [trees](../results/delayed-deletion/forests-and-tree-colors/Trees.md), [monoids](../results/delayed-deletion/forests-and-tree-colors/Monoids.md), [left edge](../results/delayed-deletion/forests-and-tree-colors/Left-edge.md) and [checks](../results/delayed-deletion/forests-and-tree-colors/Checks.md).

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 96 percent; over 99 percent for the example |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 | about 96 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. They name different minor points, except that both ask for a clearer account of the exceptional answer in the width-four example (point 1).

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The exceptional answer: Checks.md, "A concrete distinction between witnesses"** (a1, b3). The pair (1010, 0110) has two legal answers on the board, 0010 and 0011. The least is 0010, and the text picks 0011. This choice enters v and not u. With the least answer everywhere, u and v are both 0010 and this triple no longer fails. I recomputed this.
   Repair: one sentence that says so.
2. **Periods never fall: Left-edge.md, "Classical facts and the forward construction", last paragraph** (b1). The step takes a higher level with a longer first-row period. It needs that the period of row 1 does not fall when the level rises, and the text does not say this. It is not a gap. It follows from two facts that the section lists: tables project to lower levels, and a row reaches N exactly at multiples of its period. So the period at a lower level divides the period at a higher one.
   Repair: say this, or cite Proposition 3.2(d) of Dougherty and Jech.
3. **Order of two inductions: Monoids.md, "From DD", first paragraph** (a3). Products on the right must come first, for a fixed generator on the left. Products on the left come second, because their first answer may be a product. The text has the two in this order but does not say that it matters.
   Repair: state the order.
4. **A skipped step: Monoids.md, "A version with point stabilizers"** (b2). From a(x) = x it follows that a fixes x. The stabilizers of x and y are equal, so a fixes y. But a(y) = x, which is not y.
   Repair: add this.
5. **Where left-edge contexts are used: Left-edge.md, "Erasure", last sentence** (a2). The sentence speaks of the erasure proof only, and is correct. "First returns" and "Rows" also use rewrites below the root.
   Repair: optional, one clause.
6. **Notation: Left-edge.md** (a4). The link to Dougherty and Jech has a stray mark where a section sign is meant. The letter D names both a test and a number.
   Repair: correct the mark, and rename the number.

## Points judged mistaken

None.

## What I checked again

By hand:

- **Forests.** The count equivalence, and the four steps that allow cycles.
- **Trees.** The three deductions, and the replacement of (x, y) by (yx, yy).
- **Monoids.** Both inductions, the choice of the idempotent e with the largest ideal Me, and the argument that stabilizers differ.
- **Left edge.** Every rewrite in "Erasure", "First returns" and "Rows" is at a place that the left-edge test allows. No step replaces a left argument by another tree of the same color. The budget covers the nested erasures and the at most Q² row entries.

With a small script written from the definitions, not kept here:

- The width-four board has 14 masks and is complete. With the exception, both tests hold at the root for all pairs and triples. The table in Checks.md is right: u = 0010 and v = 0011 have color 0, ux = 1111 has color 4, and vx = 1110 has color 3.
- In the Laver tables of levels 1 to 8 the valuation coloring satisfies test (E), projection holds, and the first-row periods are 1, 2, 4, 4, 8, 8, 8, 8.

I found no error.

## Not checked by anyone here

- The script check.py was read but not run. Its printed counts are confirmed only in part, by the readers' own scripts.
- No formal derivation in PA was written out, and no part was checked in Lean.
- Priority was not searched.

## What the result depends on

No unproved result of this repository. The definition of DD is in the [statement file](../results/delayed-deletion/statement/delayed-deletion.md). The left-edge form also uses published facts on finite Laver tables from [Dougherty and Jech, section 3](https://arxiv.org/pdf/math/9209202#page=9). Both readers looked these up.

## Status

The status of these equivalences, and of the width-four example, goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The headers of the five files name what is covered. The script check.py and its printed output stay draft.
- The status is repeated on the [page for DD](../principles/dd.md), on the [page for LT](../principles/lt.md), on the [topic page](../results/delayed-deletion/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/delayed-deletion-and-laver.md).
- Whether DD implies LT stays **open**. The example refutes one way of getting there. It does not separate DD from LT.
- The one-word entries in `history/sources.tsv` and `site/data/source-map.json` were left alone. They repeat what the source reported for each whole file.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the six points from here.
