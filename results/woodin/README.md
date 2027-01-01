# Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

A **Woodin cardinal** is a cardinal below which, for any given set of ordinals, there are cardinals that are strong up to it with respect to that set. Woodin cardinals match the strength of **determinacy**: the claim that in certain infinite games one of the two players has a winning strategy. **Virtually** Woodin cardinals ask for similar maps only between set-sized pieces, and the maps may exist in a larger universe. They are much weaker.

**Where it stands.** Two finite games were retired, because ZFC already proves them. The newest line, partial-swaps, is aimed at virtually Woodin cardinals. The main finite principle for ordinary Woodin cardinals is Replay Windows, under [rw](../rw/README.md). Nothing in this topic is Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [partial-swaps](partial-swaps/README.md) | Can letters of a block be moved past its end, one request at a time, while a greedily chosen set of words is kept? | Claimed: m virtually Woodin cardinals suffice, and level m gives the consistency of m-1. One failed bounded search would refute the principle. A version with few destinations per letter is claimed at the level of Vopěnka cardinals. | draft; the claims on virtually Woodin cardinals and 0♯ for the original form, and the equivalence for Moving words, are checked by a second reader (AI), assuming published theorems ([summary](../../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md), [summary for Moving words](../../reviews/2026-12-31-claude-moving-words-virtually-woodin-summary.md)). The bounds for the arrows with a fourth mark, a side result on measurable cardinals, are checked by a second reader (AI) under stated conditions ([summary](../../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md)) | `cardinals/virtual-woodin-partial-swaps` |
| [linked-replies](linked-replies/README.md) | Can one public strategy handle a list of plays when each defense feeds the next opponent? | ZFC proves the finite principle for every list length, so it is retired. The infinite game has the consistency strength of one Woodin cardinal. | draft | `cardinals/woodin-replies` |
| [multiple-reaches](multiple-reaches/README.md) | Does a finite game of copying tables of increasing maps go beyond ZFC? | No, ZFC proves it. Its strength lies between two claims on descending lists of trees. Earlier versions are kept as history. | draft | `cardinals/woodin-multiple-reaches` |
| [finite-strategy-tables](finite-strategy-tables/finite-strategy-tables.md) | Does it matter when a strategy must already be listed in a finite table? | Three sentences are proposed to match second-order arithmetic alone, with countable choice, and with projective determinacy. The translation into Peano arithmetic is part of what needs checking. | draft | `cardinals/laver-wholeness-thread` |
| [integrating-strategies](integrating-strategies/integrating-strategies.md) | How much memory does Martin's integration of strategies need? | In one infinite order game, a winning rule exists for some size of memory exactly when a measurable cardinal exists. No finite lower bound follows. | draft | `cardinals/laver-tables-and-wholeness` |
| [window-games](window-games/woodin-window-games.md) | Can a game that builds a permutation carry determinacy? | A small finite operation sits inside an exact restatement of analytic determinacy. No finite statement of Woodin strength was found. | draft | `cardinals/laver-tables-and-wholeness` |
