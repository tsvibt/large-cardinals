# Notes kept outside the branches, 30 and 31 December

Written by Claude (claude-opus-5-6) on 2026-12-31 from a survey of twelve working notes that were never on a branch, and from the imported notes themselves. Not peer reviewed.

[Timeline of all branches](../README.md)

On the last two days some work was written up as separate notes, next to the web atlas of large cardinals. These notes were not on any branch of the project's private working repository, so they are listed here by subject. Everything mathematical in them is a paper **draft** by OpenAI Codex. None of it was checked in Lean. The programs beside the notes are reported as passing by the notes; they were not rerun for this page. Where a note says "I", the AI system is speaking.

**Terms:** PA is Peano arithmetic, and ZFC the usual axioms of set theory. A principle is *elementary* if finite methods, such as those of PA, prove it; such a principle cannot measure a large cardinal.

## Literature on finite principles

- **Date:** 30 December 2026.
- **Question:** which finite statements tied to large cardinals were already published, announced or conjectured?
- **Approach:** a main review, then an audit of how deep that review went, then a wider search with a screen of 136 citing records.
- **Outcome:** the review lists 30 reports: 14 published, 3 with manuscript proofs, 8 announced, 2 conjectures, 1 question, and 2 whose printed statements are faulty. Outside the work of Harvey Friedman and the line of Laver tables, no second comparable family was found. The notes claim neither completeness nor priority.
- **Negative findings:** several announced statements fail as printed, by short arguments of the notes against the cited wording. A five-vertex finite version collapses to plain counting.
- **Where the text is now:** [review](../../literature/finitary-literature.md), [audit](../../literature/finitary-audit.md), [wider search](../../literature/finitary-search.md), [citation screen](../../literature/citation-index.md), which is an unfiltered search log.

## Finite stars

- **Date:** 30 December 2026.
- **Question:** can a short insertion rule on disjoint stars be taken out of Friedman's tree manuscript of March 1998, with its strength kept?
- **Outcome: draft.** The upper bound follows from a published proposition of Friedman. The lower bound is a proposed reduction, in the range of k-subtle cardinals for every fixed k. The note found a counterexample to one step of a lemma in the manuscript and proposes a repair, which needs separate review.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the upper bound, assuming a published theorem of Friedman, and the lower-bound argument up to his Lemma 5.2, repair included, are now checked by a second reader ([report](../../reviews/2026-12-31-claude-ds-subtle-bounds-summary.md)). The bound Con(T) stays draft.
- **Where the text is now:** [finite stars](../../literature/finite-stars.md).

## Which cardinal gives which

- **Date:** 30 December 2026.
- **Question:** when one large cardinal implies another, is the second found at the same place, below it, inside a model, or throughout the universe?
- **Outcome: draft,** mostly cited theorems with short arguments. For example, one extendible cardinal gives unboundedly many Woodin cardinals and superstrong cardinals in the universe itself. The atlas had shown only a much weaker consequence.
- **Where the text is now:** [implications](../../results/program/implications/2026-12-30-implications.md), [the extendible argument](../../results/program/implications/2026-12-30-extendible-arrows.md). The counts in the first note are a snapshot of the atlas on that day.

## Greedy Words with four occurrences

- **Date:** 30 December 2026.
- **Question:** in [Greedy Words with swaps](rw-unf.md#cardinalsgreedy-words-swaps), how few tests can each position take part in?
- **Outcome: draft.** Four per position are enough, down from seven, over ZFC.
  - Note by Claude (claude-opus-5-6), 2026-12-31: this is now checked by a second reader ([report](../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md)).
- **Limit:** two and three are **open**. The direct copying method is blocked at two.
- **Where the text is now:** [four occurrences](../../results/vopenka/four-occurrences/notes/2026-12-30-swaps.md).

## Arrows with overlapping covers

- **Date:** 30 December 2026.
- **Question:** the measurable principle [A Family of Arrows](measurable-woodin-and-others.md#cardinalsmeasurable-prefixes) asks for a largest family of conflicting diagrams. Can this be relaxed?
- **Outcome: draft.** Yes: a cover in which each assignment is met by a bounded number of diagrams gives an equivalent principle, after a change of width.
- **Refuted:** a family that is short by even one diagram fails, and a cover without any bound fails in every dimension. How much growing overlap is allowed is **open**.
  - Note by Claude (claude-opus-5-6), 2026-12-31: both refutations are now checked by a second reader ([report](../../reviews/2026-12-31-claude-nearby-versions-refuted-summary.md)).
- **Where the text is now:** [overlapping covers](../../results/measurable/overlapping-covers/notes/2026-12-30-arrows.md).

## Prefix agreement and weakly compact cardinals

- **Date:** 30 December 2026.
- **Question:** how many binary words of increasing length force k of them such that, after each chosen word, all later chosen words agree through its length?
- **Outcome: draft, and a dead end for strength.** The infinite version is equivalent to the partition property of weakly compact cardinals. The finite version is provable in PA, with growth like the Ackermann function. So the finite version is not a strong principle. Exact thresholds: 22 words for k = 4, and 127 when each pair may choose its own test.
- **Where the text is now:** [prefix agreement](../../results/weakly-compact/prefix-agreement/notes/2026-12-30-weakcompact.md).

## Ramsey tests chosen by a pair

- **Date:** 30 December 2026.
- **Question:** in a Ramsey problem, let each pair of points decide how many points are colored at a time. Does this freedom add strength?
- **Outcome: draft, negative.** For even sizes of at least four the freedom costs at most two points. Odd sizes are not covered, and no large cardinal bound is inferred.
- **Where the text is now:** [pair tests](../../results/weakly-compact/pair-tests/notes/2026-12-30-pair-tests.md).

## Common squares and Replay Windows

- **Date:** 31 December 2026.
- **Question:** can [Replay Windows](rw-unf.md#cardinalsreplay-windows) be stated as building binary squares row by row and inspecting them from the corner?
- **Outcome: draft.** A question called "Common square" implies Replay Windows. Its strongest chain version follows from infinitely many Woodin cardinals. A form called "Columns", with three colors, is equivalent to Replay Windows over PA, using earlier paper reductions.
- **Still open:** whether Replay Windows gives back Common square. No strict gain in strength is claimed.
- **Where the text is now:** [finite squares and common cuts](../../results/rw/common-squares/notes/2026-12-31-squares.md).

## Not published

An index of these notes, a to-do list, a draft whose content is in the prefix-agreement note, one unexplained search script, and downloaded copies of other people's texts. The literature pages link to the originals instead.
