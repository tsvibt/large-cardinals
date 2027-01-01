# The Mitchell order of a measurable cardinal

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Mitchell order ≥ 2, Mitchell order ≥ n, Mitchell order ≥ ω, Mitchell order ≥ κ, Mitchell order ≥ κ⁺. Back to [the index](README.md).

## Definition

Let U and W be normal measures on the same cardinal κ. Write U ◁ W if U belongs to the ultrapower of V by W. This relation is well-founded. The **Mitchell order** o(κ) is its height: the supremum of the ranks of the measures, each increased by one.

So o(κ) ≥ 1 means that κ is [measurable](measurable.md), and o(κ) ≥ 2 means that some normal measure on κ is seen by another one. The atlas lists the thresholds 2, a fixed n ≥ 3, ω, κ and κ⁺.

## In terms of embeddings or reflection

If o(κ) ≥ 2, then κ is still measurable in the ultrapower by the larger measure. By reflection, measurable cardinals are unbounded below κ. So one cardinal with o(κ) ≥ 2 is stronger than many measurable cardinals below it.

## Remarks

The project's theory T_fin is ZFC with one axiom “some κ has o(κ) ≥ r” for each standard r ≥ 1.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Mitchell order ≥ 2:**

- **the same cardinal** is also [Measurable](measurable.md). One measure. Cited: [Mitchell order · Introduction](https://arxiv.org/pdf/1609.07645), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).
- **implies** [Infinitely many measurables](measurable.md). Measurables are unbounded below the critical point, so choose an increasing ω-sequence. Cited: [Mitchell order · Introduction](https://arxiv.org/pdf/1609.07645).
- **unboundedly many below it**, hence a proper class inside its rank: [Measurable](measurable.md). A normal measure sees κ measurable in its ultrapower. Reflect κ between each fixed lower bound and its image. Cited: [Mitchell order · Introduction](https://arxiv.org/pdf/1609.07645).

**From Mitchell order ≥ n:**

- **the same cardinal** is also Mitchell order ≥ 2. Weaker height. Cited: [Mitchell order · Introduction](https://arxiv.org/pdf/1609.07645).

**From Mitchell order ≥ ω:**

- **the same cardinal** is also Mitchell order ≥ n. Weaker height. Cited: [Mitchell order · Introduction](https://arxiv.org/pdf/1609.07645).

**From Mitchell order ≥ κ:**

- **the same cardinal** is also Mitchell order ≥ ω. Weaker height. Cited: [Mitchell order · Introduction](https://arxiv.org/pdf/1609.07645).

**From Mitchell order ≥ κ⁺:**

- **the same cardinal** is also Mitchell order ≥ κ. Weaker height. Cited: [Mitchell order · Introduction](https://arxiv.org/pdf/1609.07645).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Strong](strong.md), [Shelah](shelah.md)

## Published sources

- Erin Carmody, Victoria Gitman and Miha E. Habič, [*A Mitchell-like order for Ramsey and Ramsey-like cardinals*](https://arxiv.org/pdf/1609.07645), Fundamenta Mathematicae 248 (2020), 1–32. Its introduction recalls the Mitchell order on normal measures.

Project notes cited by the atlas for this entry: [UNF research notes](../results/unf/copying-jumps/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **First matches** (FM). Proposed over Peano arithmetic to be equivalent to uniform arithmetic Σ₁ reflection for T_fin. Status: draft. The uniform transfer is named there as the main point still to verify. Source: [First matches and finite Mitchell order](../results/measurable/first-matches/mitchell-order-research.md).
- **[Unique Normal Forms](../principles/unf.md)** (UNF). A draft proposes reflection for ZFC with a proper class of cardinals of maximal Mitchell order, o(κ) = (2^κ)⁺: [extenders](../results/unf/copying-jumps/UNF-extenders.md).
- Counting results for chains of normal measures: [sampling orders](../results/measurable/sampling-orders/README.md) (draft).

## Corrections by the second reader

1. The paper arXiv 1609.07645 had no author and a wrong title. Source: the [arXiv record](https://arxiv.org/abs/1609.07645).
