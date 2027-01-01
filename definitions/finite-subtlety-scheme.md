# The finite subtlety scheme

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Finite subtlety scheme. Back to [the index](README.md).

## Definition

T is ZFC with one axiom for each standard positive integer n. The axiom for n says that an [n-subtle](n-ineffable-and-n-subtle.md) cardinal exists.

## In terms of embeddings or reflection

See the page on n-subtle cardinals.

## Remarks

T is a scheme. The single axiom [“for every n”](all-subtle-degrees.md) is a different and stronger theory. If T is consistent it does not prove its own consistency, so it does not prove a principle that implies Con(T). It can still prove every fixed finite case of it.

T and the [stationary Ramsey scheme](stationary-ramsey-scheme.md) prove each other's axioms.

Harvey Friedman tied finite statements to this region in 1998. The project treats it as a comparison and not as a target.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** [n-subtle](n-ineffable-and-n-subtle.md). Take the corresponding fixed standard degree axiom.
- **implies** [Stationary Ramsey scheme](stationary-ramsey-scheme.md). For each standard k ≥ 2, take a k-subtle cardinal. There is a (k−1)-ineffable below it, hence a regular k-SRP witness by Theorems 2.2 and 2.6. Arity two also supplies arity one. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15), [Friedman · Definitions 1.6 and 1.7](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=2) (for the definition of the scheme).

**What gives this** (direct steps in the list):

- by plain implication: [All subtle degrees](all-subtle-degrees.md), [Stationary partitions Tₚ](stationary-partitions.md)

## Published sources

- Harvey Friedman, for theorems of James Baumgartner, [*Theorems 2.1–2.3 and 2.6*](https://arxiv.org/pdf/math/9811187#page=15), 1998. Added detail: title: Finite functions and the necessary use of large cardinals (standard; not from the project's sources).
- Harvey Friedman, *Finite functions and the necessary use of large cardinals*, Annals of Mathematics, 1998, [journal page](https://annals.math.princeton.edu/articles/13028).

Project notes cited by the atlas for this entry: [Finite subtlety](../results/supercompact/exact-and-cover/Strength.md), [Return maps](../results/supercompact/exact-and-cover/Return-maps.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Exact and Cover](../principles/ec.md)**, **[Crossed matchings](../principles/xm.md)**, **[Common-source copies](../principles/cs.md)**, **Team Prices** (both versions). Lower bound: over ZFC each implies Con(T). Status: draft. The argument enters Friedman's published proof at his Lemma 5.3 and relies on the rest of it. Source: [How strong are Exact and Cover?](../results/supercompact/exact-and-cover/Strength.md).
- **[Insertion on disjoint stars](../principles/ds.md)** (DS). Lower bound: Con(T) over ZFC. Status: draft and conditional, [star argument](../literature/finite-stars.md). Its first part, up to the statement of Friedman's Lemma 5.2, is checked by a second reader ([report](../reviews/2026-12-31-claude-ds-subtle-bounds-summary.md)).
- **[Exact and Cover](../principles/ec.md)**, upper bound: Σ₁ soundness of T suffices. Status: checked by a second reader over ZFC, assuming published theorems ([report](../reviews/2026-12-31-claude-ec-xm-subtle-upper-summary.md)); draft over Peano arithmetic. Whether the principles imply that soundness is **open**.
- Two further reductions to Friedman's theorem: [greedy dictionaries](../results/other/subtle-cardinals/greedy-dictionaries.md) and [greedy replies](../results/other/subtle-cardinals/greedy-replies.md) (drafts).

From the literature, not from this project, the atlas places here: Few regressive values (published; lower end); Two orders for the drops (published; lower end); Greedy trees · common ancestors (claim; lower end); Williamson’s selection rule (claim; lower end). (unverified)

## Corrections by the second reader

1. The second Friedman citation pointed to Propositions 3.2 to 3.5, which are about finite graphs and do not bear on this step. Definitions 1.6 and 1.7 of the same text define the stationary Ramsey scheme. Source: [the text](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=2). The step itself was confirmed in [Friedman 1998, Theorems 2.2 and 2.6](https://arxiv.org/pdf/math/9811187#page=15).
