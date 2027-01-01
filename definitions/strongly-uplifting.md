# Strongly uplifting cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Strongly uplifting, Uplifting. Back to [the index](README.md).

## Definition

An [inaccessible](inaccessible.md) cardinal κ is **strongly uplifting** if for every A ⊆ κ there are arbitrarily large inaccessible γ and sets B ⊆ γ such that (V_κ, ∈, A) is an elementary substructure of (V_γ, ∈, B).

Without the predicates A and B, κ is called **uplifting**.

## In terms of embeddings or reflection

The map is the inclusion. It moves nothing in V_κ and extends the predicate.

## Remarks

Every [extendible](extendible.md) cardinal is strongly uplifting. Every strongly uplifting cardinal is [strongly unfoldable](strongly-unfoldable.md).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Strongly uplifting:**

- **the same cardinal** is also Uplifting. Empty predicate. Cited: [Hamkins & Johnstone · Strongly uplifting cardinals](https://arxiv.org/pdf/1403.2788).
- **the same cardinal** is also [Strongly unfoldable](strongly-unfoldable.md). Hamkins and Johnstone, Theorem 6, gives strong unfoldability at κ. Cited: [Hamkins & Johnstone · Strongly uplifting cardinals](https://arxiv.org/pdf/1403.2788).

**From Uplifting:**

- **the same cardinal** is also [Inaccessible](inaccessible.md). By definition. Cited: [Hamkins & Johnstone · Strongly uplifting cardinals](https://arxiv.org/pdf/1403.2788), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).
- **a proper class in V** (arbitrarily large ones): [Inaccessible](inaccessible.md). The elementary extension heights are arbitrarily large inaccessibles by definition. Cited: [Hamkins & Johnstone · Strongly uplifting cardinals](https://arxiv.org/pdf/1403.2788).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Extendible](extendible.md)
- a proper class inside the rank of: [Subtle](subtle.md)

## Published sources

- Joel David Hamkins and Thomas Johnstone, [*Strongly uplifting cardinals and the boldface resurrection axioms*](https://arxiv.org/pdf/1403.2788), Archive for Mathematical Logic 56 (2017), 1115–1133.

Project notes cited by the atlas for this entry: [Research guide](../results/program/early-guides/cardinals-summary.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Delayed deletion](../principles/dd.md)** (DD), in its early form with commuting squares. Lower bound: over Peano arithmetic, it implies Σ₁ reflection for ZFC with a proper class of strongly uplifting cardinals. Status: draft, [finite squares](../results/delayed-deletion/commuting-squares/finite-squares.md). The [stationary partitions](stationary-partitions.md) bound is a separate draft.

## Corrections by the second reader

1. The title of the paper by Hamkins and Johnstone was cut short. Source: the [arXiv record](https://arxiv.org/abs/1403.2788).
