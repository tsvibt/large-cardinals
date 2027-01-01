# Strong cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Strong, Class-many strong cardinals. Back to [the index](README.md).

## Definition

A cardinal κ is **strong** if for every ordinal θ > κ there is an elementary embedding j from V to a transitive class M with critical point κ, j(κ) > θ and V_θ ⊆ M.

## In terms of embeddings or reflection

The definition is an embedding definition. The embedding may depend on θ. *Strong for a predicate A* adds that j(A) and A agree below the given height. This is the form used for [Woodin](woodin.md) cardinals.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Measurable](measurable.md). Critical point. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2), [Between strong and superstrong](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/between-strong-and-superstrong/7A8304A4D0C481D2DC4FB1B5FE1FDCD2).
- **the same cardinal** is also [Mitchell order ≥ κ⁺](mitchell-order.md). Choose height κ + 2. The resulting (κ + 2)-strength gives maximal Mitchell order, in particular at least κ⁺. See Proposition 3.2. Cited: [Mitchell order · Prop. 3.2](https://arxiv.org/pdf/1808.06390#page=10), [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Supercompact](supercompact.md)
- by plain implication: [Strong & Woodin classes](strong-and-woodin-classes.md)
- a proper class inside the rank of: [Woodin](woodin.md)
- a proper class in V from: [Ord is Woodin](ord-is-woodin.md)

## Published sources

- Joan Bagaria, [*Set Theory (Stanford Encyclopedia of Philosophy), §10*](https://plato.stanford.edu/entries/set-theory/), year not given in the atlas data.
- Thomas Jech, [*Supercompact Cardinals and the Real Line, §34*](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2), year not given in the atlas data. Added detail: chapter of Set Theory, third millennium edition, 2003 (standard; not from the project's sources).
- Stewart Baldwin, [*Between strong and superstrong*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/between-strong-and-superstrong/7A8304A4D0C481D2DC4FB1B5FE1FDCD2), Journal of Symbolic Logic 51 (1986), 547–559.

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Unique Normal Forms](../principles/unf.md)** (UNF). A proper class of strong cardinals is part of its lower bound. See [strong and Woodin classes](strong-and-woodin-classes.md).
- **Selectors**. Two selectors that share one copy are proposed as a characterization of strong cardinals, with a finite version aimed at Σ₁ reflection (draft, [One selector, two selectors, and a color](../results/strong/extender-selectors/extender-selectors.md)). A variant with two products on tables: [hit products](../results/strong/hit-products/hit-products.md) (draft).
- The collection [What survives copying?](../results/strong/copying-and-restrictions/README.md) records that it has no accepted finite principle at this strength.

## Corrections by the second reader

1. The entry for *Between strong and superstrong* had no author or year in its main line. Source: the [publisher's record](https://doi.org/10.2307/2274012).
