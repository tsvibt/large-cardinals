# Subtle cardinals, and “Ord is essentially subtle”

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Subtle. Back to [the index](README.md).

## Definition

A regular uncountable cardinal κ is **subtle** if for every list of sets Aα ⊆ α (α < κ) and every closed unbounded C ⊆ κ there are α < β in C with Aα = Aβ ∩ α.

**Ord is essentially subtle.** This is a scheme of ZFC, or ZF, about definable classes. For every definable closed unbounded class D of ordinals and every definable assignment of a nonempty family E(α) of subsets of α to each α, with set parameters allowed, there are α < β in D and a set X in E(β) with X ∩ α in E(α).

## In terms of embeddings or reflection

By a theorem of Bagaria and Lücke, “Ord is essentially subtle” is equivalent over ZFC to having, for each standard n, a proper class of C⁽ⁿ⁾-[strongly unfoldable](strongly-unfoldable.md) cardinals. Here C⁽ⁿ⁾ is the class of ordinals λ such that V_λ is a Σₙ-elementary substructure of V. An inaccessible κ is C⁽ⁿ⁾-strongly unfoldable if for every λ > κ in C⁽ⁿ⁾ and every κ-model M there is an elementary map j from M to a transitive set N with critical point κ, j(κ) > λ and V_λ ⊆ N, such that V_λ is a Σₙ-elementary substructure of the rank V_{j(κ)} computed in N.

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

- Philipp Lücke, [*Structural reflection, shrewd cardinals and the size of the continuum*](https://arxiv.org/pdf/2101.04552#page=3), 2021 (year of the arXiv number).
- Harvey Friedman, [*Subtle cardinals and linear orderings*](https://www.sciencedirect.com/science/article/pii/S0168007200000191), 2001 (year from the citation index in `literature/`).
- Philipp Lücke, [*Weak compactness cardinals for strong logics and subtlety properties of the class of ordinals*](https://www.math.uni-hamburg.de/personen/luecke/publications/wcompact.pdf#page=2), Journal of the London Mathematical Society 112 (2025). Definition 1.3, Definition 2.1 and Theorem 2.4. It takes all three from Joan Bagaria and Philipp Lücke, *Patterns of structural reflection in the large-cardinal hierarchy*, Transactions of the American Mathematical Society 377 (2024), 3397–3447.

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Unique Normal Forms](../principles/unf.md)** (UNF). First set-theoretic lower bound: over Peano arithmetic, UNF implies uniform Π⁰₂ reflection for ZFC + “Ord is essentially subtle”. Status: draft, [from copying jumps to set theory](../results/unf/copying-jumps/UNF-sets.md). Later drafts claim more.
- **[Exact and Cover](../principles/ec.md)** and related principles use the higher degrees: see [n-subtle](n-ineffable-and-n-subtle.md).

## Corrections by the second reader

1. The equivalence was credited to Lücke alone. The paper cited credits it to Bagaria and Lücke. Source: [Lücke, Theorem 2.4](https://www.math.uni-hamburg.de/personen/luecke/publications/wcompact.pdf#page=7).
2. “C⁽ⁿ⁾-strongly unfoldable” was used without a definition. Source: [the same paper, Definition 2.1](https://www.math.uni-hamburg.de/personen/luecke/publications/wcompact.pdf#page=6).
3. Two papers by Lücke had no title or a shortened one. Sources: the first page of each, and the [publisher's record](https://doi.org/10.1112/jlms.70215) for the journal.
