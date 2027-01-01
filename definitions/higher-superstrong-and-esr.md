# Finite higher superstrongness and exact structural reflection

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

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

The word “eligible” is defined precisely in Bagaria and Lücke, Definitions 9.1 and 9.2. This page only gives the shape.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** [Superstrong](superstrong.md). N = 1. Cited: [Between strong and superstrong](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/between-strong-and-superstrong/7A8304A4D0C481D2DC4FB1B5FE1FDCD2).

## Published sources

- Joan Bagaria and Philipp Lücke, [*Huge Reflection*](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf) (corrected version; the sources give no year).

Project notes cited by the atlas for this entry: [Finite schemes](../results/laver/root-descent/large-cardinals-and-root-descent.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- The comparison of the three schemes: [finite schemes note](../results/laver/root-descent/large-cardinals-and-root-descent.md). Status: draft.
