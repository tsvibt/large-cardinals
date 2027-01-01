# Huge cardinals: overlapping triples

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

A cardinal is **huge** if it is the first ordinal moved by a truth-preserving map of the universe into an inner model that contains all sequences of its own elements whose length is the image of that cardinal.

Principle **P**, overlapping triples, asks about finite multiplication tables with the law x(yz) = (xy)(xz). Each element has a level. Can such a table have arbitrarily many marked levels, so that every increasing triple of marks is the list of levels of x, xx and x(xx) for some x?

**Where it stands.** One huge cardinal implies P (draft). Then P was given an elementary, primitive recursive construction. That construction and its exact number of levels are checked by a second reader (Claude), assuming parts of earlier notes that are drafts ([report](../../reviews/2026-12-31-claude-p-elementary-construction-summary.md)). That the proof can be carried out in Peano arithmetic is a draft. So P is finished as a large cardinal candidate. The stronger question that grew out of it is the principle F, under [f](../f/README.md). Nothing here is Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [overlapping-triples](overlapping-triples/) | Does P need a huge cardinal? | No, if the last construction is right: Peano arithmetic proves P. The least number of ordinary levels for k marks satisfies w(2) = 2 and w(k+1) = 1 + 2^(w(k)-1). | draft; the last construction, the formula for w(k) and two refutations are checked by a second reader | `cardinals/huge-elementary`, `cardinals/huge-lower` |

## Inside overlapping-triples

The folder keeps fifteen job folders side by side, because their scripts refer to each other by folder name. All are draft, except the two main claims of huge-elementary-8 and the claims of huge-elementary-6 and huge-elementary-7 marked below.

| folder | what it does |
|---|---|
| [fixed-huge-candidates](overlapping-triples/2026-12-26-fixed-huge-candidates/README.md) | states P and derives it from one huge cardinal |
| [huge-elementary](overlapping-triples/2026-12-26-huge-elementary/README.md) | four marks need exactly 28 elements |
| [huge-elementary-2](overlapping-triples/2026-12-26-huge-elementary-2/README.md) | five marks, in a table of 2,932 elements |
| [huge-elementary-3](overlapping-triples/2026-12-26-huge-elementary-3/README.md) | partial ways to add a crossing to a given table |
| [huge-elementary-4](overlapping-triples/2026-12-26-huge-elementary-4/README.md) | the smallest four-mark table is unique |
| [huge-elementary-5](overlapping-triples/2026-12-26-huge-elementary-5/README.md) | doubling a table while adding a long crossing |
| [huge-elementary-6](overlapping-triples/2026-12-26-huge-elementary-6/README.md) | counterexamples to the chain comparison proposed in huge-lower-5; checked by a second reader, assuming parts of earlier notes that are drafts ([report](../../reviews/2026-12-31-claude-p-chain-comparisons-refuted-summary.md)) |
| [huge-elementary-7](overlapping-triples/2026-12-26-huge-elementary-7/README.md) | six marks at the minimum of 65,537 levels; counterexample to the revised bound proposed in huge-lower-6; both checked in the same way (same report) |
| [huge-elementary-8](overlapping-triples/2026-12-26-huge-elementary-8/README.md) | **the general construction**, for every number of marks |
| [huge-lower](overlapping-triples/2026-12-26-huge-lower/README.md) | many labels must share one row pattern |
| [huge-lower-2](overlapping-triples/2026-12-26-huge-lower-2/README.md) | whole rows can be recovered from a single pattern; some pairs need long tests |
| [huge-lower-3](overlapping-triples/2026-12-26-huge-lower-3/README.md) | crossing triples force long tests or extra levels |
| [huge-lower-4](overlapping-triples/2026-12-26-huge-lower-4/README.md) | what a second crossing keeps and what it loses |
| [huge-lower-5](overlapping-triples/2026-12-26-huge-lower-5/README.md) | a conditional growth bound for the number of levels |
| [huge-lower-6](overlapping-triples/2026-12-26-huge-lower-6/README.md) | what a later crossing reads from earlier ones; a revised growth test |

The "lower" notes looked for signs of strength and never claimed a consistency bound. They hoped that w(k) might outgrow every primitive recursive function. The recurrence in huge-elementary-8 rules that out, if it is right. That last remark is this page's reading of the two sets of notes; the "lower" notes do not record it.
