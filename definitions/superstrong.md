# Superstrong cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction.

In the atlas: Superstrong, Class-many superstrongs. Back to [the index](README.md).

## Definition

A cardinal κ is **superstrong** if there is an elementary embedding j from V to a transitive class M with critical point κ and V_{j(κ)} ⊆ M.

## In terms of embeddings or reflection

Compare [strong](strong.md): there the height of the rank inside M is chosen first. Here it is given by the embedding itself.

## Remarks

Superstrong does not appear as an endpoint of any bound of this project.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Shelah](shelah.md). Same embedding. Cited: [Between strong and superstrong](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/between-strong-and-superstrong/7A8304A4D0C481D2DC4FB1B5FE1FDCD2), [Shelah cardinal · Definition](https://en.wikipedia.org/wiki/Shelah_cardinal), [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).
- **unboundedly many below it**, hence a proper class inside its rank: [Shelah](shelah.md). Martin, Theorem 6.2.7, gives a normal measure concentrating on Shelah cardinals below κ. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Almost huge](almost-huge.md)
- by plain implication: [All finite n-superstrong](higher-superstrong-and-esr.md)
- unboundedly many below: [Supercompact](supercompact.md)
- a proper class in V from: [Extendible](extendible.md)

## Published sources

- Stewart Baldwin, [*Between strong and superstrong*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/between-strong-and-superstrong/7A8304A4D0C481D2DC4FB1B5FE1FDCD2), Journal of Symbolic Logic 51 (1986), from p. 547.

Project notes cited by the atlas for this entry: [Finite schemes](../results/laver/root-descent/large-cardinals-and-root-descent.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Deletion](../principles/deletion.md)** (D). The model built in the lower bound also has a proper class of superstrong cardinals (draft, [the choice note](../results/supercompact/increasing-lists-lower-bound/choice.md)).
- An infinite extension problem that moves from measurable to superstrong: [Superstrongness, binary tables and first disagreements](../results/measurable/grid-and-path-windows/superstrong/Superstrong-and-first-disagreements.md) (draft). Its finite versions give no new independence result.

## Corrections by the second reader

- The reference now names its author, volume and year. Source: the journal page linked there.
