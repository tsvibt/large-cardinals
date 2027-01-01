# Virtually Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's write-ups linked below. Not peer reviewed.

Back to [the index](README.md).

## Definition

This notion is not in the atlas's hierarchy table. The project takes it from Dimopoulos, Gitman and Nielsen, Definitions 4.1 to 4.3, and its notes do not restate the definition. What the notes use is this characterization.

A virtually Woodin cardinal δ is [inaccessible](inaccessible.md), and for every predicate on H_δ there are unboundedly many κ < δ that are *virtually extendible* below δ for that predicate. H_δ is the set of sets of hereditary size less than δ.

## In terms of embeddings or reflection

**Virtual** means that the elementary maps between sets of V are allowed to exist only in a set-forcing extension of V. So the maps need not be in V, while the structures are. Compare *remarkable* cardinals in [the index](README.md).

## Remarks

Virtually Woodin cardinals are far weaker than [Woodin](woodin.md) cardinals (standard; not from the project's sources). The draft records that the existence of [0♯](zero-sharp.md) already suffices for the principle below.

## Published sources

- Stamatis Dimopoulos, Victoria Gitman and Dan Saattrup Nielsen, [arXiv 2109.06079](https://arxiv.org/pdf/2109.06079) (2021), Definitions 4.1–4.3, Proposition 4.4, Theorem 4.5. The project's notes give no title. The first names are (standard; not from the project's sources).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Partial Swaps](../principles/partial-swaps.md)** (P), with a shorter form called Moving words. Over ZFC, P is claimed to be equivalent to the consistency of the scheme “at least m virtually Woodin cardinals” for each standard m. For m fixed intervals: m such cardinals suffice, and consistency of m−1 follows. Status: for [the original version](../results/woodin/partial-swaps/virtual.md), checked by a second reader (Claude, claude-opus-5-6), assuming published results of Dimopoulos, Gitman and Nielsen ([summary of two reports](../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md)). For [Moving words](../results/woodin/partial-swaps/words.md), the equivalence with the same scheme has the same status under the same assumption ([summary of two reports](../reviews/2026-12-31-claude-moving-words-virtually-woodin-summary.md)).
