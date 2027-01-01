# Weakly compact cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction.

In the atlas: Weakly compact, Class-many weakly compacts. Back to [the index](README.md).

## Definition

An uncountable cardinal κ is **weakly compact** if every coloring of its pairs with two colors has a homogeneous set of size κ.

Equivalently, κ is [inaccessible](inaccessible.md) and every tree of height κ whose levels have size less than κ has a branch of length κ.

## In terms of embeddings or reflection

**As reflection.** κ is inaccessible and Π¹₁-indescribable. That is: if a statement “for all subsets of V_κ, …” with a first-order rest is true in (V_κ, ∈, A), then it is true in (V_α, ∈, A ∩ V_α) for some α < κ.

## Remarks

This reflection gives [Mahlo](mahlo.md) cardinals unboundedly below κ, and the [diagonal Mahlo](diagonal-mahlo.md) property at κ.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Weakly compact:**

- **the same cardinal** is also [Diagonal D(κ,κ)](diagonal-mahlo.md). Induct on β < κ. Reflect the earlier stage D(κ,β) together with an arbitrary club and bound by Π¹₁ indescribability. Earlier D tests below κ are first-order over Vκ, and the top club test is universal second-order. Cited: [Weak compactness and Mahlo reflection](https://arxiv.org/pdf/1111.0462).
- **unboundedly many below it**, hence a proper class inside its rank: [Mahlo](mahlo.md). Π¹₁ reflection with a club predicate gives Mahlo cardinals unbounded below κ. Cited: [Weak compactness and Mahlo reflection](https://arxiv.org/pdf/1111.0462).

**From Class-many weakly compacts:**

- **implies** [Diagonal Mahlo · F](diagonal-mahlo.md). At a weakly compact κ the diagonal test holds by induction. Reflect that Π¹₁ test with an arbitrary club predicate and bound to obtain stationarily many diagonal witnesses below κ. Apply at arbitrarily large κ. Cited: [Weak compactness and Mahlo reflection](https://arxiv.org/pdf/1111.0462).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Weakly Ramsey](ramsey.md), [Unfoldable](strongly-unfoldable.md), Totally indescribable, Πᵐₙ-indescribable, [Almost ineffable](ineffable.md)

## Published sources

- Joan Bagaria, [*Set Theory (Stanford Encyclopedia of Philosophy), §10*](https://plato.stanford.edu/entries/set-theory/), year not given in the atlas data.
- Toshiyasu Arai, [*Proof theory of weak compactness*](https://arxiv.org/pdf/1111.0462), 2011 (year of the arXiv number). The atlas calls it “Weak compactness and Mahlo reflection”.

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- Two finite experiments started here and do not reach the strength of a weakly compact cardinal. [Prefix agreement](../results/weakly-compact/prefix-agreement/notes/2026-12-30-weakcompact.md): Peano arithmetic proves the finite version (draft). [Pair tests](../results/weakly-compact/pair-tests/notes/2026-12-30-pair-tests.md): one proposed source of extra strength is ruled out (draft).

## Corrections by the second reader

- The reference had no author and a label in place of its title. Source: the first page of the paper. Its introduction does state the Mahlo facts cited here.
