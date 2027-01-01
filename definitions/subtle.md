# Subtle cardinals, and “Ord is essentially subtle”

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

In the atlas: Subtle. Back to [the index](README.md).

## Definition

A regular uncountable cardinal κ is **subtle** if for every list of sets Aα ⊆ α (α < κ) and every closed unbounded C ⊆ κ there are α < β in C with Aα = Aβ ∩ α.

**Ord is essentially subtle.** This is a scheme of ZFC, or ZF, about definable classes. For every definable closed unbounded class D of ordinals and every definable assignment of a nonempty family E(α) of subsets of α to each α, with set parameters allowed, there are α < β in D and a set X in E(β) with X ∩ α in E(α).

## In terms of embeddings or reflection

By a theorem of Lücke, as cited in the project, “Ord is essentially subtle” is equivalent over ZFC to having, for each standard n, a proper class of C⁽ⁿ⁾-[strongly unfoldable](strongly-unfoldable.md) cardinals.

## Remarks

Subtle asks for only two coherent points, but inside any prescribed closed unbounded set. A subtle cardinal is [inaccessible](inaccessible.md). Subtlety alone does not make the cardinal [weakly compact](weakly-compact.md). Yet V_κ has stationarily many strongly uplifting cardinals.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Inaccessible](inaccessible.md). Subtle cardinals are strongly inaccessible. See Theorem 2.3. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).
- **a proper class inside its rank V_κ**, in the sense of V_κ: [Strongly uplifting](strongly-uplifting.md). Hamkins and Johnstone, Theorem 7. Stationarily many smaller cardinals are strongly uplifting as computed in Vκ. Cited: [Hamkins & Johnstone · Strongly uplifting cardinals](https://arxiv.org/pdf/1403.2788).

**What gives this** (direct steps in the list):

- at the same cardinal: [n-subtle](n-ineffable-and-n-subtle.md), [Almost ineffable](ineffable.md)
- unboundedly many below: [Almost ineffable](ineffable.md)

## Published sources

- Philipp Lücke, [*Structural reflection and shrewd cardinals*](https://arxiv.org/pdf/2101.04552#page=3), 2021 (year of the arXiv number).
- Harvey Friedman, [*Subtle cardinals and linear orderings*](https://www.sciencedirect.com/science/article/pii/S0168007200000191), 2001 (year from the citation index in `literature/`).
- Philipp Lücke, [paper on weak compactness and subtlety of Ord](https://www.math.uni-hamburg.de/personen/luecke/publications/wcompact.pdf#page=2), Definition 1.3 and Theorem 2.4 (the project cites it by link, without title or year).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Unique Normal Forms](../principles/unf.md)** (UNF). First set-theoretic lower bound: over Peano arithmetic, UNF implies uniform Π⁰₂ reflection for ZFC + “Ord is essentially subtle”. Status: draft, [from copying jumps to set theory](../results/unf/copying-jumps/UNF-sets.md). Later drafts claim more.
- **[Exact and Cover](../principles/ec.md)** and related principles use the higher degrees: see [n-subtle](n-ineffable-and-n-subtle.md).
