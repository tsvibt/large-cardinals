# Ramsey cardinals and their neighbours

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Ramsey, Class-many Ramseys, Super Ramsey, Strongly Ramsey, Weakly Ramsey. Back to [the index](README.md).

## Definition

An uncountable cardinal κ is **Ramsey** if for every coloring of the finite subsets of κ with two colors there is a set H ⊆ κ of size κ such that the color of a finite subset of H depends only on its size.

## In terms of embeddings or reflection

**With small models (Gitman).** Every A ⊆ κ belongs to a transitive weak κ-model M that has an elementary embedding into a transitive N with critical point κ, where M and N have the same subsets of κ, together with a countable completeness condition.

Here a *κ-model* is a transitive set of size κ that contains κ, satisfies ZFC without Power Set, and is closed under sequences of length less than κ. A *weak* κ-model need not be closed. The variants are:

- **weakly Ramsey**: weak κ-models, no completeness condition;
- **strongly Ramsey**: κ-models;
- **super Ramsey**: κ-models that are elementary in H(κ⁺).

## Remarks

The least Ramsey cardinal is not itself [ineffable](ineffable.md), although ineffable cardinals are unbounded below every Ramsey cardinal. So this is a case where the stronger property gives smaller witnesses and not the same one.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Ramsey:**

- **the same cardinal** is also Weakly Ramsey. Same κ. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).
- **the same cardinal** is also Rowbottom. The simultaneous partition property gives the Rowbottom thinning property. See Jech, §17. Cited: [Jech · Partition properties, §17](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/17-large_cardinals.pdf#page=21).
- **unboundedly many below it**, hence a proper class inside its rank: Weakly Ramsey. Gitman, Theorem 1.7, gives the limit assertion. These small-model or partition witnesses below κ are absolute to Vκ. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).

**From Super Ramsey:**

- **the same cardinal** is also Strongly Ramsey. Forget elementarity in H(κ⁺). Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).
- **unboundedly many below it**, hence a proper class inside its rank: Strongly Ramsey. Gitman, Theorem 1.7, gives the limit assertion. These small-model or partition witnesses below κ are absolute to Vκ. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).

**From Strongly Ramsey:**

- **the same cardinal** is also Ramsey. Ramsey consequence. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).
- **unboundedly many below it**, hence a proper class inside its rank: Ramsey. Gitman, Theorem 1.7, gives the limit assertion. These small-model or partition witnesses below κ are absolute to Vκ. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).

**From Weakly Ramsey:**

- **the same cardinal** is also [Weakly compact](weakly-compact.md). Same κ. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).
- **the same cardinal** is also [Almost ineffable](ineffable.md). Gitman’s weak ineffability is the unbounded agreement property called almost ineffable here. See Theorem 3.3. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).
- **unboundedly many below it**, hence a proper class inside its rank: [Ineffable](ineffable.md). Gitman, Theorems 1.7 and 3.7. There are completely ineffable cardinals unbounded below κ. The least Ramsey itself is not ineffable. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Measurable](measurable.md)
- by plain implication: [Two measurables + Ramsey](two-measurables-and-a-ramsey.md)
- unboundedly many below: [Measurable](measurable.md)

## Published sources

- Victoria Gitman, [*Ramsey-like cardinals*](https://arxiv.org/pdf/0801.4723#page=3), 2008 (year of the arXiv number).
- Joan Bagaria, [*Set Theory (Stanford Encyclopedia of Philosophy), §10*](https://plato.stanford.edu/entries/set-theory/), first published 2014, revised 2023.

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **Leftmost Paths**. A Ramsey cardinal above the measurable ones is part of the upper hypothesis. See [two measurables and a Ramsey](two-measurables-and-a-ramsey.md).

## Corrections by the second reader

1. The step from weakly Ramsey to weakly compact also cited arXiv 1111.0462. That paper is about the proof theory of weakly compact cardinals, not about Ramsey-like ones. Gitman is the source for the step. Source: the [arXiv record](https://arxiv.org/abs/1111.0462); [Gitman, Theorem 1.1 and Definition 1.2](https://arxiv.org/pdf/0801.4723#page=2).
2. The dates of the encyclopedia article were missing. Source: [the article](https://plato.stanford.edu/entries/set-theory/).
