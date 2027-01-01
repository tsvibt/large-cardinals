# C⁽ⁿ⁾-extendible cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 2 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: C⁽ⁿ⁾-extendible · n ≥ 2. Back to [the index](README.md).

## Definition

Fix a standard integer n. A cardinal κ is **C⁽ⁿ⁾-extendible** if for every λ > κ there is an elementary map j from V_λ to some V_θ with critical point κ and j(κ) > λ, such that V_{j(κ)} gives correct answers to Σₙ questions about V (V_{j(κ)} is a Σₙ-elementary substructure of V).

## In terms of embeddings or reflection

This is the definition of [extendible](extendible.md) with correctness of the image added. For n = 1 the extra condition holds automatically, as the atlas notes. The atlas row is for n ≥ 2.

## Remarks

For n ≥ 2 one such cardinal gives a proper class of [supercompact](supercompact.md) cardinals in V. One plain extendible cardinal is only recorded as giving supercompact cardinals below itself.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Extendible](extendible.md). Drop correctness. Cited: [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664), [Tsaprounis · On extendible cardinals and the GCH](https://myria.math.aegean.gr/~ktsap/extendibles_gch.pdf), [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).
- **unboundedly many below it**, hence a proper class inside its rank: [Extendible](extendible.md). Σ₄ correctness reflects the existence of an extendible above each bound below κ. Extendibility is Π₃, so the witnesses in Vκ also work in V. Cited: [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664).
- **a proper class in V** (arbitrarily large ones): [Supercompact](supercompact.md). Vκ has unboundedly many supercompacts. This Π₄ assertion transfers by Σ₄ correctness. Supercompactness is Π₂, using the normal fine measure test inside every sufficiently tall full rank. Cited: [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664), [Tsaprounis · C⁽ⁿ⁾-extendibles, p. 4](https://myria.math.aegean.gr/~ktsap/cnext.pdf#page=4).

**What gives this** (direct steps in the list):

- a proper class in V from: [Vopěnka scheme](vopenka-scheme.md)

## Published sources

- Joan Bagaria, [*C⁽ⁿ⁾-cardinals*](https://arxiv.org/pdf/1908.09664), Archive for Mathematical Logic 51 (2012), 213–240; on arXiv since 2019.

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- Used in the comparison note [what follows from what](../results/program/implications/2026-12-30-implications.md) (draft). Correctness of targets in this sense also occurs in the lower bound for **Deletion**: see [supercompact](supercompact.md).

## Corrections by the second reader

1. The title of Tsaprounis's paper was wrong. Source: [its title page](https://myria.math.aegean.gr/~ktsap/extendibles_gch.pdf).
2. Bagaria's paper appeared in 2012; the page gave only the year of the arXiv copy. Source: the [arXiv record](https://arxiv.org/abs/1908.09664).
