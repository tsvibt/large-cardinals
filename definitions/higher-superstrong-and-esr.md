# Finite higher superstrongness and exact structural reflection

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: All finite n-superstrong, Sequential Π₁-ESR. Back to [the index](README.md).

## Definition

**n-superstrong, S(n).** There is an elementary j from V to a transitive class M with critical point κ and V_{κₙ} ⊆ M, where κₙ is the n-th image of κ under j.

**Sequential Π₁ exact structural reflection, ESR(n).** There are cardinals λ₀ < … < λₙ such that, for each eligible class of structures with n predicates (given by a parameter-free Π₁ definition), every structure in the class with predicate ranks λ₁,…,λₙ receives an elementary embedding from a structure in the class with predicate ranks λ₀,…,λₙ₋₁.

Each gives a scheme, with one axiom for each standard positive n.

## In terms of embeddings or reflection

S(n) keeps a whole rank inside the target. H(n), [n-hugeness](n-huge.md), asks for closure under sequences, which is more. The project's note records, for each n ≥ 1:

- H(n) implies S(n), and S(n+2) implies H(n);
- H(n) implies ESR(n), and ESR(n+1) implies H(n).

So the three schemes prove the same things once all finite n are taken together. The levels do not match one by one.

## Remarks

The word “eligible” is defined precisely in Bagaria and Lücke, Definition 9.1. (Their Definition 9.2 is about a different notion, weakly exact cardinals, which they use to measure the principle.) This page only gives the shape.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** [Superstrong](superstrong.md). This is the case n = 1 of the definition (Bagaria and Lücke, Definition 8.8). For superstrong cardinals see also Stewart Baldwin, [Between strong and superstrong](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/between-strong-and-superstrong/7A8304A4D0C481D2DC4FB1B5FE1FDCD2), Journal of Symbolic Logic 51 (1986).

## Published sources

- Joan Bagaria and Philipp Lücke, [*Huge Reflection*](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf) (corrected version). Published in Annals of Pure and Applied Logic 174 (2023), no. 1, paper 103171; the corrected text is also [arXiv 2106.01462](https://arxiv.org/abs/2106.01462).

Project notes cited by the atlas for this entry: [Finite schemes](../results/laver/root-descent/large-cardinals-and-root-descent.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- The comparison of the three schemes: [finite schemes note](../results/laver/root-descent/large-cardinals-and-root-descent.md). Status: draft.

## Corrections by the second reader

1. The pointer to the definition of the reflection principle named one definition too many. Source: [Bagaria and Lücke, §9](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf).
2. “N = 1” was a misprint for n = 1, and the definition that gives the step was not cited. Source: the same paper, Definition 8.8.
3. The year and journal of the paper were missing. Source: the comment on the [arXiv record](https://arxiv.org/abs/2106.01462), as found by a web search.
