# Mahlo cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Mahlo, Class-many Mahlos, Weakly Mahlo. Back to [the index](README.md).

## Definition

A strongly [inaccessible](inaccessible.md) cardinal κ is **Mahlo** if the strongly inaccessible cardinals below κ are stationary in κ: every closed unbounded subset of κ contains one.

κ is **weakly Mahlo** if it is weakly inaccessible and the regular cardinals below κ are stationary in κ.

## In terms of embeddings or reflection

This is a reflection statement: inaccessibility of κ is met inside every closed unbounded subset of κ.

## Remarks

Stationary is more than unbounded. Some inaccessible cardinal below a Mahlo cardinal is itself a limit of inaccessible cardinals. Repeating the definition gives the [iterated stages](diagonal-mahlo.md).

The **finite Mahlo scheme** in the index has one axiom for each standard n, asserting a strongly n-Mahlo cardinal. It belongs to statements of Harvey Friedman in the literature part of the atlas.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Mahlo:**

- **the same cardinal** is also [Inaccessible limit](inaccessible.md). Stationarily many inaccessibles are unbounded. The Mahlo cardinal itself is inaccessible.
- **the same cardinal** is also Weakly Mahlo. The stationary set of inaccessibles consists of regular cardinals.
- **unboundedly many below it**, hence a proper class inside its rank: [Inaccessible](inaccessible.md). The definition gives stationarily many inaccessibles below κ.

**From Weakly Mahlo:**

- **the same cardinal** is also [Weakly inaccessible](inaccessible.md). By definition. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Lücke · Structural reflection and shrewd cardinals](https://arxiv.org/pdf/2101.04552#page=3).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [α-Mahlo](diagonal-mahlo.md)
- by plain implication: [Diagonal Mahlo · F](diagonal-mahlo.md), Finite Mahlo scheme
- unboundedly many below: [Weakly compact](weakly-compact.md)

## Published sources

- Joan Bagaria, [*Set Theory (Stanford Encyclopedia of Philosophy), §10*](https://plato.stanford.edu/entries/set-theory/), first published 2014, revised 2023.
- Toshiyasu Arai, [*Proof theory of weak compactness*](https://arxiv.org/pdf/1111.0462), on arXiv since 2011; published version [doi:10.1142/S0219061313500037](https://doi.org/10.1142/S0219061313500037). Its introduction recalls that every closed unbounded subset of a weakly compact cardinal contains a Mahlo cardinal.
- Philipp Lücke, [*Structural reflection, shrewd cardinals and the size of the continuum*](https://arxiv.org/pdf/2101.04552#page=3), on arXiv since 2021; accepted by the Journal of Mathematical Logic.

Project notes cited by the atlas for this entry: [Lean · Mahlo](../lean/cardinals/MAHLO.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Σ₁ soundness of ZFC with arbitrarily large Mahlo cardinals follows from F: `mahlo_reflection_of_triples`, **Lean-checked** as the source reports. See [MAHLO.md](../lean/cardinals/MAHLO.md). The [diagonal](diagonal-mahlo.md) version is stronger.

## Corrections by the second reader

1. The paper arXiv 1111.0462 had no author and a wrong title. Source: the [arXiv record](https://arxiv.org/abs/1111.0462) and the paper's introduction.
2. The title of Lücke's paper was cut short. Source: the [arXiv record](https://arxiv.org/abs/2101.04552).
3. The dates of the encyclopedia article were missing. Source: [the article](https://plato.stanford.edu/entries/set-theory/).
