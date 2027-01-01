# Ineffable and almost ineffable cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Ineffable, Almost ineffable, Class-many ineffables. Back to [the index](README.md).

## Definition

Let κ be a regular uncountable cardinal. A *κ-list* assigns to each α < κ a set Aα ⊆ α.

- κ is **ineffable** if for every κ-list there is a set A ⊆ κ such that A ∩ α = Aα for stationarily many α.
- κ is **almost ineffable** if for every κ-list there is a set H ⊆ κ of size κ such that Aα = Aβ ∩ α for all α < β in H.

## In terms of embeddings or reflection

**With partitions.** κ is ineffable exactly when every two-coloring of its pairs is constant on the pairs from some stationary set.

**With small embeddings** (Holy, Lücke and Njegomir, Lemma 5.5). κ is ineffable exactly when, for all sufficiently large cardinals θ and every κ-list, there are a transitive set M and an elementary embedding j from M to H(θ) that sends its critical point to κ, such that the list is in the range of j and the entry of the list at the critical point belongs to M. Here H(θ) is the set of all sets whose transitive closure has size less than θ.

## Remarks

Ineffable means coherent on a stationary set. Almost ineffable means coherent on an unbounded set. Both are [weakly compact](weakly-compact.md).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Ineffable:**

- **the same cardinal** is also Almost ineffable. Stationary implies unbounded. Cited: [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), [Friedman · Subtle cardinals and linear orderings](https://www.sciencedirect.com/science/article/pii/S0168007200000191).
- **the same cardinal** is also [Inaccessible](inaccessible.md). Same κ. Cited: [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).
- **unboundedly many below it**, hence a proper class inside its rank: Almost ineffable. Baumgartner’s limit theorem gives κ many lower witnesses at the same arity. These list tests are local. See Theorem 2.2. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).

**From Almost ineffable:**

- **the same cardinal** is also [Subtle](subtle.md). Coherent pair on a club. Cited: [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), [Friedman · Subtle cardinals and linear orderings](https://www.sciencedirect.com/science/article/pii/S0168007200000191), [Lücke · Structural reflection and shrewd cardinals](https://arxiv.org/pdf/2101.04552#page=3).
- **the same cardinal** is also [Weakly compact](weakly-compact.md). Almost ineffability implies weak compactness. Subtlety alone does not give weak compactness at the same cardinal. Cited: [Friedman · Subtle cardinals, p. 14](https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/subtlecardinals-1tod0i8.pdf#page=14).
- **unboundedly many below it**, hence a proper class inside its rank: [Subtle](subtle.md). Baumgartner’s limit theorem gives κ many lower witnesses at the same arity. These list tests are local. See Theorem 2.2. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Measurable](measurable.md), [Weakly Ramsey](ramsey.md), [n-ineffable](n-ineffable-and-n-subtle.md), [n-almost ineffable](n-ineffable-and-n-subtle.md)
- by plain implication: [ω-Erdős](omega-erdos.md), [Stationary partitions Tₚ](stationary-partitions.md), [Iterated ineffability](iterated-ineffability.md), [Stationary Ramsey scheme](stationary-ramsey-scheme.md)
- unboundedly many below: [Weakly Ramsey](ramsey.md), [n-subtle](n-ineffable-and-n-subtle.md) for n ≥ 2
- a proper class in V from: [Stationary partitions Tₚ](stationary-partitions.md)

## Published sources

- Peter Holy, Philipp Lücke and Ana Njegomir, [*Small embedding characterizations for large cardinals*](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), on arXiv since 2017 ([arXiv 1708.06103](https://arxiv.org/abs/1708.06103)).
- Harvey Friedman, [*Subtle cardinals and linear orderings*](https://www.sciencedirect.com/science/article/pii/S0168007200000191), 2001 (year from the citation index in `literature/`).

Project notes cited by the atlas for this entry: [F statement](../results/f/full-domain-triples/README.md), [Research guide](../results/program/early-guides/cardinals-summary.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Delayed deletion](../principles/dd.md)** (DD). The case n = 2 of its lower bound theory is a proper class of ineffable cardinals (draft). See [stationary partitions](stationary-partitions.md).
- **[Full-Domain Triples](../principles/f.md)**: see [iterated ineffability](iterated-ineffability.md).

## Corrections by the second reader

1. “n-subtle gives ineffable cardinals below” holds for n ≥ 2 only. For n = 1 it fails: an ineffable cardinal is subtle, so the least subtle cardinal has no ineffable cardinal below it. Source: [Friedman 1998, Theorem 2.2](https://arxiv.org/pdf/math/9811187#page=15).
2. The small embedding form was mentioned without its statement. Source: [the paper](https://arxiv.org/pdf/1708.06103#page=10), Lemma 5.5.
3. The title and year of the paper by Holy, Lücke and Njegomir were missing or marked as not sourced. Source: the [arXiv record](https://arxiv.org/abs/1708.06103).
