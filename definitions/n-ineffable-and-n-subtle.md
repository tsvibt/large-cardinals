# n-ineffable, n-almost ineffable and n-subtle cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: n-ineffable, n-almost ineffable, n-subtle. Back to [the index](README.md).

## Definition

Fix a positive integer n and a regular uncountable cardinal κ. Assign to each increasing n-tuple a from κ a subset S(a) of its least element. A set H ⊆ κ is *homogeneous* if for any two n-tuples a, b from H the sets S(a) and S(b) agree below the smaller of the two least elements.

- κ is **n-ineffable** if every such assignment has a *stationary* homogeneous set.
- κ is **n-almost ineffable** if every such assignment has a homogeneous set of size κ.
- κ is **n-subtle** if, for every such assignment and every closed unbounded C ⊆ κ, there is a homogeneous set of n+1 points of C.

The atlas entries are for a fixed n ≥ 2. For n = 1 these are [ineffable, almost ineffable](ineffable.md) and [subtle](subtle.md) cardinals.

## In terms of embeddings or reflection

**With partitions (Baumgartner).** κ is n-ineffable exactly when every two-coloring of its (n+1)-element subsets is constant on those of some stationary set.

## Remarks

**Order of strength.** At a fixed n, n-ineffable implies n-almost ineffable, which implies n-subtle, and in each step there are unboundedly many of the weaker kind below. An (n+1)-subtle cardinal has n-ineffable cardinals below it. So the three hierarchies interleave.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From n-ineffable:**

- **the same cardinal** is also n-almost ineffable. Weaken stationarity. Cited: [Friedman · Subtle cardinals and linear orderings](https://www.sciencedirect.com/science/article/pii/S0168007200000191).
- **the same cardinal** is also [Ineffable](ineffable.md). Lower the tuple arity to one, using Theorem 2.1. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).
- **unboundedly many below it**, hence a proper class inside its rank: n-almost ineffable. Baumgartner’s limit theorem gives κ many lower witnesses at the same arity. These list tests are local. See Theorem 2.2. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).

**From n-almost ineffable:**

- **the same cardinal** is also n-subtle. Restrict to a club. Cited: [Friedman · Subtle cardinals and linear orderings](https://www.sciencedirect.com/science/article/pii/S0168007200000191).
- **the same cardinal** is also [Almost ineffable](ineffable.md). Lower the tuple arity to one, using Theorem 2.1. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).
- **unboundedly many below it**, hence a proper class inside its rank: n-subtle. Baumgartner’s limit theorem gives κ many lower witnesses at the same arity. These list tests are local. See Theorem 2.2. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).

**From n-subtle:**

- **the same cardinal** is also [Subtle](subtle.md). One-place specialization. Cited: [Friedman · Subtle cardinals and linear orderings](https://www.sciencedirect.com/science/article/pii/S0168007200000191), [Lücke · Structural reflection and shrewd cardinals](https://arxiv.org/pdf/2101.04552#page=3).
- **unboundedly many below it**, hence a proper class inside its rank, for n ≥ 2 only: [Ineffable](ineffable.md). Lower to 2-subtle at the same cardinal, then apply the limit clause of Theorem 2.2 for k = 1. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).

**What gives one of these** (direct steps in the list):

- at the same cardinal: Remarkable, [Measurable](measurable.md)
- by plain implication: [Finite subtlety scheme](finite-subtlety-scheme.md), [Stationary Ramsey scheme](stationary-ramsey-scheme.md)
- a proper class in V from: [Stationary partitions Tₚ](stationary-partitions.md)

## Published sources

- Harvey Friedman, [*Subtle cardinals and linear orderings*](https://www.sciencedirect.com/science/article/pii/S0168007200000191), 2001 (year from the citation index in `literature/`).
- Harvey Friedman, *Finite functions and the necessary use of large cardinals*, Annals of Mathematics, 1998, [journal page](https://annals.math.princeton.edu/articles/13028), §2, for Baumgartner's theorems.

Project notes cited by the atlas for this entry: [F statement](../results/f/full-domain-triples/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Exact and Cover](../principles/ec.md)**: one (n+1)-subtle cardinal gives order n of the separated Rank Exact form (checked by a second reader, assuming published theorems, [report](../reviews/2026-12-31-claude-ec-xm-subtle-upper-summary.md); source: [How strong are Exact and Cover?](../results/supercompact/exact-and-cover/Strength.md)).
- **[Crossed matchings](../principles/xm.md)**: (2k+1)-ineffability for 2k+1 marks (checked by a second reader, assuming published theorems, [report](../reviews/2026-12-31-claude-ec-xm-subtle-upper-summary.md); source: [How strong are Exact and Cover?, section 7](../results/supercompact/exact-and-cover/Strength.md#crossed-matchings)).
- **Team Prices** with weaker rules on the marks: finite levels of ineffability suffice (draft, [shared models](../results/supercompact/exact-and-cover/shared-models.md)).
- An early lower bound for **[Full-Domain Triples](../principles/f.md)**: Σ₁ reflection for ZFC with a proper class of cardinals that are m-subtle for every m (draft, [all finite subtleties](../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md)). Later drafts claim more.

## Corrections by the second reader

1. The page allows n = 1, but “n-subtle gives ineffable cardinals below” holds for n ≥ 2 only. For n = 1 it fails: an ineffable cardinal is subtle, so the least subtle cardinal has no ineffable cardinal below it. Source: [Friedman 1998, Theorem 2.2](https://arxiv.org/pdf/math/9811187#page=15), and the atlas entry in [`hierarchy.js`](../site/data/hierarchy.js), which asks for n ≥ 2.
