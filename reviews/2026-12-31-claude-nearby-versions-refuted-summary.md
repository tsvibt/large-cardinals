# Summary of two reports: five nearby versions of Arrows and Extremal Trees are false

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-nearby-versions-refuted-a.md), [report b](2026-12-31-claude-nearby-versions-refuted-b.md) and the arguments they read, at commit 955a9dd2d97b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and wrote neither
other vendor: yes
claim: five variants are false. (1) Two Equal Maxima with the chosen set taken from the same row, for k = 4 at every n ≥ 4. (2) A Family of Arrows with cliques one diagram short, for every k ≥ 4 and n > k. (3) A Family of Arrows with covers of unbounded overlap, for every k ≥ 4 and n > k. (4) Extremal Trees with covers of unbounded overlap and the parity condition on all sibling pairs, for d = 2, k = 6 and every n ≥ 1. (5) The form of Extremal Trees by partial maps, with the family also closed under all restrictions, for d = h = 2 and every n ≥ 1.
verdict: holds as written

No error and no gap stands. Seven minor points stand, one of them only in part. They ask for clearer wording, not for a changed argument. The principles themselves are not refuted.

Each principle says: for all parameters some n works for every input. To refute a variant it is enough to fix the parameters and give a bad input for every n.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | 97 to 98 percent for each part |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 | about 98 percent for all five together |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where each refutation is

| no. | place |
|---|---|
| 1 | [Rows.md, "The counterexample"](../results/measurable/arrows/Rows.md#the-counterexample) |
| 2 | [overlapping covers, "A clique short by one fails"](../results/measurable/overlapping-covers/notes/2026-12-30-arrows.md#a-clique-short-by-one-fails) |
| 3 | [overlapping covers, "Unrestricted covers fail"](../results/measurable/overlapping-covers/notes/2026-12-30-arrows.md#unrestricted-covers-fail) |
| 4 | [trees, last paragraph of "Stronger cover theorem"](../results/rw/conflicting-trees/README.md#stronger-cover-theorem) |
| 5 | [Alternatives, section 3](../results/rw/conflicting-trees/Alternatives.md#3-the-exact-obstruction-to-hereditary-closure) |

Parts 4 and 5 use a four-coloring from [RW.md, "Why we still need adaptive offers"](../results/program/quantifier-tradeoffs/RW.md#why-we-still-need-adaptive-offers).

## Where the reports differ

They contradict each other on no step.

- **The tree covers.** Both find the stated bound of six internal vertices true but loose. Report a says that only parents at depth zero and one matter. Report b adds that three internal vertices suffice, and that both offending pairs can lie at one parent. Both are right.
- **The splitting of a block in part 1.** Report b asks for a reason in the text. Report a uses the fact without comment. The fact is right (point 6).
- **Extra results.** Only report b gives a hand example showing that closure under restrictions is really needed in part 5, and a remark on the one-level version (see below).

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The name of part 1** (a1, in part). The refutation concerns Two Equal Maxima. It is not an argument about the displayed Arrows question. A short title can lose this. Rows.md itself says it in its first paragraph, so nothing needs to change there.
2. **Short steps left to the reader: trees, last paragraph of "Stronger cover theorem"** (a2). Sibling sets of one parity are as large as possible, because they have 2^n members. The pattern in the second case contains a sibling pair, and this fixes the parity of the scale.
   Repair: one sentence for each.
3. **The loose bound: same paragraph** (a2, b1). The offending pairs have parents at depth zero or one.
   Repair: say "at depth at most one, using at most three internal vertices".
4. **The parameters: same paragraph** (a2, b3). The text does not say that failure is shown for d = 2, k = 6 and every n. The page for [Extremal Trees](../principles/et.md) did not say it either. It does now.
   Repair: name them in the note too.
5. **Which coloring: same paragraph** (a3). RW.md has a finite coloring and an infinite one. They differ when no marker is visible. The words "set the final leaf count to one" suggest the infinite one, since the finite one already has that count.
   Repair: name one. I checked that the argument works for both.
6. **The splits in a block: Rows.md, first sentence of the even and of the odd case** (b2). All positions of one parity split because the block has 2^n rows. This is explained in [Maxima.md](../results/measurable/arrows/Maxima.md#the-extremal-family).
   Repair: a link.
7. **The role of restrictions: Alternatives, section 3** (a4). The even half does not use them. In the odd half the first step is not needed if the given map already has j = 2.
   Repair: one clause for each.

## Points judged mistaken

None, apart from the part of a1 that asks for a change to the first paragraph of Rows.md.

## What I checked again

I went through all five refutations by hand, with the definitions in [Arrows.md](../results/measurable/arrows/Arrows.md#the-question) and [Maxima.md](../results/measurable/arrows/Maxima.md#the-question).

- **Part 1.** The sets that can be chosen, both parities, the ends t = 5 and t = n + 1, and n = 4.
- **Parts 2 and 3.** No arrow can advance. Each descent excludes every level, also at the two added end bits. The padding has enough room because n > k.
- **Part 4.** Both cases, the count of internal vertices, n = 1, and that the coloring has the prescribed counts.
- **Part 5.** The even half, the chain from j = 2 to j = n in the odd half, and n = 1.

I also wrote a small script from the definitions. It is not kept here. It found no exception in these ranges:

- part 1 for n = 4 to 14, with every choice of last bits in the odd case;
- parts 2 and 3 for k = 4 and 5 and n = k + 1 to k + 3, with all outputs and all pairs a < h;
- the scales used in parts 4 and 5, from the prescribed counts, for n up to 39. Every choice of sides in the odd case was tried for n up to 12.

The script does not build the colorings or the families of trees.

## A remark in report b, outside the claim

The note claims the failure of tree covers only for the condition on all sibling pairs. Report b sketches why the same coloring also defeats the version that tests one level only, with d = 2 and k = 9. I followed the sketch and found no fault. It is a new argument by a reader, so it is a **draft**. No page states it as a result.

## Not checked by anyone here

- The positive results in the same files: covers with bounded overlap, the repaired same-row version, sections 1 and 2 of Alternatives.md, and the equivalence of the form by partial maps with them. The refutations do not use them. They matter for how close a false variant is to a principle.
- The remark in RW.md that one computable coloring works for all widths, and the reversal there.
- The scripts in the repository. Nobody ran them.
- No part was checked in Lean.

## What the result depends on

Only the definitions and the cyclic construction of a coloring with prescribed counts. Both readers and I checked that construction for this coloring. No published theorem, no large cardinal and no other result of this repository is used.

## Status

The status of the five refutations goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it. Both readers read the whole argument of each refutation. Neither wrote it, both come from the other vendor, and both say "holds as written". There is no further condition.

- The five variants were already called **refuted**. They still are, now by checked arguments.
- The headers of Rows.md, of the note on overlapping covers, of the note on trees and of Alternatives.md name the checked claims. All other claims there keep their status.
- The header of RW.md is unchanged. Its own claim, that offers fixed in advance fail, was not one of the five.
- The status is repeated on the pages for [A Family of Arrows](../principles/arrows.md), [Extremal Trees](../principles/et.md) and [Leftmost Paths](../principles/lp-plus.md), on the topic pages for [measurable cardinals](../results/measurable/README.md) and [Replay Windows](../results/rw/README.md), in the [history table](../history/README.md), and in dated notes in the history entries.
- The one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json` stay, because the files hold other claims too. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the notes can take the points from here.
