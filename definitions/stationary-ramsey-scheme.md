# The stationary Ramsey scheme (SRP)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Stationary Ramsey scheme. Back to [the index](README.md).

## Definition

SRP is ZFC with one axiom for each standard positive integer k. The axiom for k says: there is an infinite cardinal λ such that every coloring of the k-element subsets of λ with two colors is constant on the k-element subsets of some stationary subset of λ.

**SRP⁺** has one sentence that quantifies over all k inside set theory.

## In terms of embeddings or reflection

On a regular uncountable cardinal the property for (n+1)-element sets is [n-ineffability](n-ineffable-and-n-subtle.md) (Baumgartner). The atlas explains how to pass from λ to a regular cardinal.

## Remarks

SRP and the [finite subtlety scheme](finite-subtlety-scheme.md) imply each other, axiom by axiom, with a shift in the index.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** [Ineffable](ineffable.md). Pass to the regular cofinality via a continuous cofinal sequence. A stationary homogeneous set meets its club range stationarily, so the indices yield the regular-witness version. Countable cofinality is excluded by coloring by the first coordinate in a split into two cofinal pieces. At arity two apply Theorem 2.6 for ineffability. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15), [Friedman · Definitions 1.6 and 1.7](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=2), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).
- **implies** [n-ineffable](n-ineffable-and-n-subtle.md). Pass to the regular cofinality via a continuous cofinal sequence. A stationary homogeneous set meets its club range stationarily, so the indices yield the regular-witness version. Countable cofinality is excluded by coloring by the first coordinate in a split into two cofinal pieces. At each fixed arity n+1, Theorem 2.6 gives n-ineffability. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15), [Friedman · Definitions 1.6 and 1.7](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=2).

**What gives this** (direct steps in the list):

- by plain implication: [Finite subtlety scheme](finite-subtlety-scheme.md)

## Published sources

- Harvey Friedman, [*Order invariant graphs and finite incompleteness*](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=2), extended abstract, June 22, 2014. Definitions 1.6 and 1.7 define the scheme and SRP⁺.
- Harvey Friedman, for theorems of James Baumgartner, [*Theorems 2.1–2.3 and 2.6*](https://arxiv.org/pdf/math/9811187#page=15), 1998. Added detail: title: Finite functions and the necessary use of large cardinals (standard; not from the project's sources).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- No project principle has this scheme as the end of a bound under this name. Many statements of Harvey Friedman in the literature part of the atlas are reported as equivalent to Con(SRP). The atlas records for each one whether it is a publication, a manuscript or an announcement.
- The lower bound theory for **[Delayed deletion](../principles/dd.md)** is the version with arbitrarily large witnesses: see [stationary partitions](stationary-partitions.md).

From the literature, not from this project, the atlas places here: Free reductions · low coordinates (announced; upper and lower end); Four nested independent sets (announced; upper and lower end); Stable richness · two samples (announced; upper and lower end); Invariant free choice (claim; upper and lower end); Choice with midpoint (claim; upper and lower end); Kernels in finite games (announced; upper and lower end); Upper shift kernels (announced; upper and lower end); Shifted free sequences (announced; upper and lower end).

## Corrections by the second reader

1. Friedman's text was listed under “3.2–5” instead of its title, and without a year. Source: [its first page](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf).
2. The same text was cited at Propositions 3.2 to 3.5, which are about finite graphs. The definition of the scheme is in Definitions 1.6 and 1.7. Source: [page 2 of the text](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=2).
