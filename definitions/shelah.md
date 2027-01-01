# Shelah cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Shelah, Class-many Shelah cardinals. Back to [the index](README.md).

## Definition

A cardinal κ is a **Shelah cardinal** if for every function f from κ to κ there is an elementary embedding j from V to a transitive class M with critical point κ and V_{j(f)(κ)} ⊆ M.

## In terms of embeddings or reflection

The definition is an embedding definition. The embedding may depend on f.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Measurable](measurable.md). Critical point. Cited: [Shelah cardinal · Definition](https://en.wikipedia.org/wiki/Shelah_cardinal), [Between strong and superstrong](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/between-strong-and-superstrong/7A8304A4D0C481D2DC4FB1B5FE1FDCD2), [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).
- **the same cardinal** is also [Woodin limit of Woodins](infinitely-many-woodins.md). A Shelah cardinal is Woodin and a normal measure concentrates on smaller Woodins. See Theorem 6.2.8. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).
- **the same cardinal** is also [Mitchell order ≥ κ⁺](mitchell-order.md). Use f(α) = α + 2 in the Shelah test. The resulting (κ + 2)-strength gives maximal Mitchell order, in particular at least κ⁺. See Proposition 3.2. Cited: [Mitchell order · Prop. 3.2](https://arxiv.org/pdf/1808.06390#page=10), [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).
- **unboundedly many below it**, hence a proper class inside its rank: [Woodin](woodin.md). Martin, Theorem 6.2.8, gives a normal measure concentrating on Woodin cardinals below κ. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Superstrong](superstrong.md)
- unboundedly many below: [Superstrong](superstrong.md)

## Published sources

- Wikipedia, [*Shelah cardinal, definition*](https://en.wikipedia.org/wiki/Shelah_cardinal), year not given in the atlas data.
- Stewart Baldwin, [*Between strong and superstrong*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/between-strong-and-superstrong/7A8304A4D0C481D2DC4FB1B5FE1FDCD2), Journal of Symbolic Logic 51 (1986), 547–559.
- Donald A. Martin, [*Determinacy of Infinitely Long Games, Theorems 6.2.6–9*](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341), year not given in the atlas data. Added detail: book manuscript (standard; not from the project's sources).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- Used in the comparison note [what follows from what](../results/program/implications/2026-12-30-implications.md) (draft): a superstrong cardinal is Shelah, and a Shelah cardinal is both [measurable](measurable.md) and [Woodin](woodin.md).
- **[Shelah agreement](../results/woodin/shelah-agreement/README.md)** (SA). Upper bound: one Shelah cardinal suffices. Lower bound: the consistency of ZFC with a proper class of measurable cardinals. Both are checked by a second reader ([summary](../reviews/shelah-agreement/summary.md); all readers are the same model as the writer). Whether it gives back the consistency of a Shelah cardinal is open. Added by Claude (claude-opus-5-6), 2027-01-01.

## Corrections by the second reader

1. The entry for *Between strong and superstrong* had no author or year in its main line. Source: the [publisher's record](https://doi.org/10.2307/2274012).
