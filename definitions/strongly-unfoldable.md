# Strongly unfoldable (shrewd) cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Strongly unfoldable, Unfoldable. Back to [the index](README.md).

## Definition

A κ-model is a transitive set of size κ that contains κ, satisfies ZFC without Power Set, and is closed under sequences of length less than κ.

An [inaccessible](inaccessible.md) cardinal κ is **strongly unfoldable** if for every κ-model M and every ordinal θ there is an elementary map j from M to a transitive set N with critical point κ, j(κ) > θ and V_θ ⊆ N.

Without the demand V_θ ⊆ N, κ is called **unfoldable**.

## In terms of embeddings or reflection

**As reflection (shrewdness).** For every formula Φ, every ordinal α and every A ⊆ V_κ: if Φ(A, κ) holds in V_{κ+α}, then there are β and γ below κ such that Φ(A ∩ V_β, β) holds in V_{β+γ}. The equivalence is [Lücke, Theorem 1.3](https://arxiv.org/pdf/2107.12722#page=2).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Strongly unfoldable:**

- **the same cardinal** is also Unfoldable. Drop rank inclusion. Cited: [Unfoldability · Model embeddings](https://arxiv.org/pdf/1506.03364#page=20), [Lücke · Structural reflection and shrewd cardinals](https://arxiv.org/pdf/2101.04552#page=3), [Lücke · Strong unfoldability and shrewdness](https://arxiv.org/abs/2107.12722).
- **the same cardinal** is also Totally indescribable. All finite types. Cited: [Unfoldability · Model embeddings](https://arxiv.org/pdf/1506.03364#page=20), [Lücke · Structural reflection and shrewd cardinals](https://arxiv.org/pdf/2101.04552#page=3), [Lücke · Strong unfoldability and shrewdness](https://arxiv.org/abs/2107.12722).

**From Unfoldable:**

- **the same cardinal** is also [Weakly compact](weakly-compact.md). Same κ. Cited: [Unfoldability · Model embeddings](https://arxiv.org/pdf/1506.03364#page=20), [Lücke · Strong unfoldability and shrewdness](https://arxiv.org/abs/2107.12722), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Strongly uplifting](strongly-uplifting.md)

## Published sources

- Philipp Lücke, Luca Motto Ros and Philipp Schlicht, [*The Hurewicz dichotomy for generalized Baire spaces*](https://arxiv.org/pdf/1506.03364#page=20), Israel Journal of Mathematics 216 (2016), 973–1022. The links above call it “Unfoldability · Model embeddings”. The cited page defines strongly unfoldable cardinals, not unfoldable ones.
- Philipp Lücke, [*Structural reflection, shrewd cardinals and the size of the continuum*](https://arxiv.org/pdf/2101.04552#page=3), 2021 (year of the arXiv number).
- Philipp Lücke, [*Strong unfoldability, shrewdness and combinatorial consequences*](https://arxiv.org/abs/2107.12722), 2021 (year of the arXiv number).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **Selectors**. The rule with one selector is proposed as a characterization of strongly unfoldable cardinals, with a finite version aimed at Σ₁ reflection (draft, [One selector, two selectors, and a color](../results/strong/extender-selectors/extender-selectors.md)).
- **[Unique Normal Forms](../principles/unf.md)**: through “Ord is essentially subtle”. See [subtle](subtle.md).

## Corrections by the second reader

1. In the reflection form it was not said that α is an arbitrary ordinal and A an arbitrary subset. Source: [Lücke, Definition 1.4](https://arxiv.org/pdf/2101.04552#page=3).
2. The paper arXiv 1506.03364 had no author and a wrong title. Source: the [arXiv record](https://arxiv.org/abs/1506.03364).
3. The titles of both papers by Lücke were cut short. Sources: the arXiv records [2101.04552](https://arxiv.org/abs/2101.04552) and [2107.12722](https://arxiv.org/abs/2107.12722).
