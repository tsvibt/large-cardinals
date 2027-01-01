# Stationary partitions in every finite arity (the scheme Tₚ)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Stationary partitions Tₚ. Back to [the index](README.md).

## Definition

Tₚ is ZFC with one axiom for each standard n ≥ 2. The axiom for n says: there are arbitrarily large regular uncountable κ such that every coloring of the increasing n-tuples from κ with two colors is constant on the n-tuples from some *stationary* subset of κ.

A set is stationary in κ if it meets every closed unbounded subset of κ.

## In terms of embeddings or reflection

At n = 2 the property is [ineffability](ineffable.md). In general the property for (n+1)-tuples is [n-ineffability](n-ineffable-and-n-subtle.md), by a theorem of Baumgartner. So Tₚ says that for each standard n there is a proper class of n-ineffable cardinals. The cardinals may change with n.

## Remarks

The [stationary Ramsey scheme](stationary-ramsey-scheme.md) asks for one witness in each arity. Tₚ asks for arbitrarily large ones.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** [Class-many ineffables](ineffable.md). Arity two. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15). For the definition of ineffable: [Holy · slides on small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).
- **implies** [Finite subtlety scheme](finite-subtlety-scheme.md). For each fixed degree, stationary partitions one arity higher give ineffability at that degree, hence subtlety. This gives a scheme. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).
- **a proper class in V** (arbitrarily large ones): [n-ineffable](n-ineffable-and-n-subtle.md). Fix standard n ≥ 2. Apply Tₚ at arity n+1 above any bound and use Baumgartner’s equivalence, Theorem 2.6. Witnesses may vary with n. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).
- **a proper class in V** (arbitrarily large ones): [Ineffable](ineffable.md). The pair case is equivalent to ineffability on a regular uncountable cardinal. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).

**What gives this** (direct steps in the list):

- by plain implication: [Class-many measurables](measurable.md)

## Published sources

The atlas cites no published source for the definition itself, only project notes. Published sources cited for the relations above:

- Peter Holy, [*Small embedding characterizations of large cardinals, and internal large cardinals*](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), slides of a talk, April 11, 2017. The paper on the same subject is Peter Holy, Philipp Lücke and Ana Njegomir, [*Small embedding characterizations for large cardinals*](https://arxiv.org/abs/1708.06103), Annals of Pure and Applied Logic 170 (2019), 251–271.
- Harvey Friedman, for theorems of James Baumgartner, [*Theorems 2.1–2.3 and 2.6*](https://arxiv.org/pdf/math/9811187#page=15), 1998. Added detail: title: Finite functions and the necessary use of large cardinals (standard; not from the project's sources).

Project notes cited by the atlas for this entry: [Research guide](../results/program/early-guides/cardinals-summary.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Delayed deletion](../principles/dd.md)** (DD). Lower bound: over Peano arithmetic, DD implies uniform arithmetic Σ₁ reflection for Tₚ. Status: draft, [lower bound draft](../results/delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md). The source says that neither the adaptation nor its form in Peano arithmetic has been independently verified. Two readers here (Claude) say that it holds as written, assuming the parts taken from Hu's preprint. Those parts are not checked here, so the status stays draft ([report](../reviews/2026-12-31-claude-dd-lower-stationary-partitions-summary.md)).

## Corrections by the second reader

1. The step to ineffable cardinals was cited to slides that define ineffability but do not state the partition form in arity two. Source now given: [Friedman 1998, Theorem 2.6](https://arxiv.org/pdf/math/9811187#page=15).
2. The link called a paper by Holy, Lücke and Njegomir opens the slides of a talk by Holy. Both are now named. Sources: the [first slide](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf) and the [publisher's record of the paper](https://doi.org/10.1016/j.apal.2018.10.002).
