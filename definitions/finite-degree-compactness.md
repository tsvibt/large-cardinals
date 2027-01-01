# Finite degrees of compactness (two schemes of this project)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Shared · finite degrees, Private · finite degrees. Back to [the index](README.md).

## Definition

Write ℶ₀(κ) = κ and ℶₘ₊₁(κ) = 2 to the power ℶₘ(κ). Fix a sufficiently large *finite* part of ZFC as a base. Then add one axiom for each standard m ≥ 1:

- **Shared scheme**: there is a regular uncountable κ with a *normal fine* κ-complete ultrafilter on P_κ(ℶₘ(κ)).
- **Private scheme**: the same with *fine* only.

The cardinal κ may change with m. The base does not depend on m.

## In terms of embeddings or reflection

These are local pieces of [supercompactness](supercompact.md) and [strong compactness](strongly-compact.md). Each axiom asks for the ultrafilter at one bounded size only.

## Remarks

The corresponding single axiom, “for every m there is such a κ”, over full ZFC, proves that there is a transitive model of ZFC in which the scheme is arithmetically sound (that is, its Σ₁ theorems about numbers are true). So the scheme is strictly weaker in consistency strength, under the usual consistency assumption. The note does not claim to name the smallest finite base.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** Private · finite degrees. With the same finite base, forget normality at each standard degree.

**What gives one of these** (direct steps in the list):

- by plain implication: [Supercompact](supercompact.md), [Strongly compact](strongly-compact.md)

## Published sources

The atlas cites no published source for this entry, only project notes.

Project notes cited by the atlas for this entry: [Improved bounds](../results/supercompact/exact-and-cover/Weaker-bounds.md), [Team Prices](../results/supercompact/exact-and-cover/team-prices.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **Team Prices**, private and shared versions. Upper bound: over Peano arithmetic, Σ₁ soundness of the private (shared) scheme implies the private (shared) principle. Status: checked by a second reader ([report](../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md)), [Weaker upper bounds](../results/supercompact/exact-and-cover/Weaker-bounds.md). The lower bound is consistency of the [finite subtlety scheme](finite-subtlety-scheme.md). Its status is draft.

## Corrections by the second reader

1. The page said that the scheme itself has a transitive model “in which it is sound”. The note claims a transitive model of ZFC together with the sentence “the scheme is arithmetically sound”. Source: §1 of [Improved bounds](../results/supercompact/exact-and-cover/Weaker-bounds.md).
