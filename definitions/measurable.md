# Measurable cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 4 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Measurable, Class-many measurables, Infinitely many measurables, n measurables · n ≥ 2. Back to [the index](README.md).

## Definition

An uncountable cardinal κ is **measurable** if there is a nonprincipal κ-complete ultrafilter on κ. So the subsets of κ are split into large and small ones, single points are small, and an intersection of fewer than κ large sets is large.

The atlas also lists: at least n measurable cardinals for a fixed n ≥ 2, infinitely many, and a proper class.

## In terms of embeddings or reflection

κ is measurable exactly when it is the critical point of an elementary embedding of V into a transitive class. One direction takes the ultrapower of V by the ultrafilter.

A **normal** measure is one for which every function with f(α) < α on a large set is constant on a large set. Every measurable cardinal has one (standard; not from the project's sources).

## Remarks

A measurable cardinal is [n-ineffable](n-ineffable-and-n-subtle.md) for every finite n, and is [Ramsey](ramsey.md). Unboundedly many cardinals below it are Ramsey.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Measurable:**

- **the same cardinal** is also Real-valued measurable. Two-valued measure. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), [Real-valued measurability · §5](https://arxiv.org/pdf/2504.13708#page=25).
- **the same cardinal** is also [Super Ramsey](ramsey.md). Same κ and unboundedly below. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).
- **the same cardinal** is also [Strongly Ramsey](ramsey.md). Same κ. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).
- **the same cardinal** is also [Ineffable](ineffable.md). Same κ. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).
- **the same cardinal** is also [n-ineffable](n-ineffable-and-n-subtle.md). For a fixed finite arity, induct on the arity and take diagonal intersections in a normal measure. The homogeneous set has measure one, hence is stationary. Use the (n+1)-tuple characterization of n-ineffability. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).
- **implies** [0♯ exists](zero-sharp.md). Restrict to L. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), [Jech · Large cardinals and L](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf).
- **implies** [All subtle degrees](all-subtle-degrees.md). Fix a normal measure. Finite induction gives homogeneous sets for every finite arity, uniformly in the degree. This supplies the single quantified subtlety axiom. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15).
- **unboundedly many below it**, hence a proper class inside its rank: [Super Ramsey](ramsey.md). Gitman, Theorem 1.7, gives the limit assertion. These small-model or partition witnesses below κ are absolute to Vκ. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).
- **unboundedly many below it**, hence a proper class inside its rank: [Ramsey](ramsey.md). Gitman, Theorem 1.7, even gives super Ramsey witnesses below κ. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).

**From Class-many measurables:**

- **implies** Infinitely many measurables. Choose a sequence. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Mitchell order · Introduction](https://arxiv.org/pdf/1609.07645).
- **implies** [Stationary partitions Tₚ](stationary-partitions.md). For a fixed finite arity, induct on the arity and take diagonal intersections in a normal measure. The homogeneous set has measure one, hence is stationary. Apply this above every ordinal bound, separately for each standard arity. Cited: [Baumgartner via Friedman · 2.1–3, 2.6](https://arxiv.org/pdf/math/9811187#page=15), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).
- **implies** [Iterated ineffability](iterated-ineffability.md). For each list, the normal ultrapower supplies a common branch agreeing on a measure-one set. Intersect it with any measure-one input. Induction keeps all measure-one sets positive at successors and at every limit of the indicated iteration. Cited: [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).

**From Infinitely many measurables:**

- **implies** n measurables · n ≥ 2. Finite prefix. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Mitchell order · Introduction](https://arxiv.org/pdf/1609.07645).
- **implies** [Two measurables + Ramsey](two-measurables-and-a-ramsey.md). Use the third measurable as a Ramsey cardinal above the first two. Cited: [Gitman · Ramsey-like cardinals](https://arxiv.org/pdf/0801.4723#page=3).

**From n measurables · n ≥ 2:**

- **implies** Measurable. One witness. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Supercompact](supercompact.md), [Strongly compact](strongly-compact.md), [Shelah](shelah.md), [Strong](strong.md), [Mitchell order ≥ 2](mitchell-order.md)
- by plain implication: [Mitchell order ≥ 2](mitchell-order.md), [Woodin](woodin.md), [Two measurables + Ramsey](two-measurables-and-a-ramsey.md)
- unboundedly many below: [Woodin](woodin.md), [Mitchell order ≥ 2](mitchell-order.md)

## Published sources

- Joan Bagaria, [*Set Theory (Stanford Encyclopedia of Philosophy), §10*](https://plato.stanford.edu/entries/set-theory/), first published 2014, revised 2023.
- Peter Holy, Philipp Lücke and Ana Njegomir, [*Small embedding characterizations for large cardinals*](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), on arXiv since 2017 ([arXiv 1708.06103](https://arxiv.org/abs/1708.06103)).
- Erin Carmody, Victoria Gitman and Miha E. Habič, [*A Mitchell-like order for Ramsey and Ramsey-like cardinals*](https://arxiv.org/pdf/1609.07645), Fundamenta Mathematicae 248 (2020), 1–32. Its introduction recalls the Mitchell order on normal measures.
- Tobias Fritz and Antonio Lorenzin, [*Categories of abstract and noncommutative measurable spaces*](https://arxiv.org/pdf/2504.13708#page=25), Advances in Mathematics 488 (2026), 110793. This is the source cited above as “Real-valued measurability”. It recalls the definition and does not study large cardinals.

Project notes cited by the atlas for this entry: [UNF research notes](../results/unf/copying-jumps/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **Leftmost Paths** (L_d and L_d⁺). For each fixed d, over Peano arithmetic, L_{d+1}⁺ implies uniform arithmetic Σ₁ reflection for ZFC with at least d measurable cardinals, and that reflection implies L_d. Status: checked by a second reader (Claude), assuming parts of an earlier draft and a published theorem of Martin ([report](../reviews/2026-12-31-claude-lp-measurable-bounds-summary.md)), [One board, one strategy](../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md). For L₂⁺ this gives reflection for one measurable cardinal.
- **[A Family of Arrows](../principles/arrows.md)**. “For every d, L_d” is argued to be equivalent over Peano arithmetic to a question about one family of finite diagrams: [A family of arrows](../results/measurable/arrows/Arrows.md) (draft). For each fixed d, the version A_d is equivalent to L_d, so A_{d+2} implies the reflection for d measurable cardinals, and that reflection implies A_d. Status: checked by a second reader (Claude), assuming the bounds for Leftmost Paths ([report](../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md)). An infinite increasing sequence of measurable cardinals proves the full question. A variant, the fourth mark, is equivalent over Peano arithmetic to reflection for ZFC with, for each d, a sequence of measurable cardinals of length ω·d. Both are in [the fourth mark](../results/woodin/partial-swaps/singular.md). Status of both: checked by a second reader (Claude). The upper bounds assume a published theorem of Martin, and the lower bound uses parts of an earlier draft ([report](../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md)).
- **[Bounded descent in Cᵢ terms](../principles/cd.md)**. One measurable cardinal suffices (draft; no lower bound is known here): [review](../literature/finitary-search.md).
- **[Exact and Cover](../principles/ec.md)** cannot imply consistency of ZFC with a measurable cardinal, if that theory is consistent, because a measurable cardinal proves them (draft, [How strong are Exact and Cover?](../results/supercompact/exact-and-cover/Strength.md)).

## Corrections by the second reader

1. The paper arXiv 1609.07645 had no author and a wrong title. Source: the [arXiv record](https://arxiv.org/abs/1609.07645).
2. The source cited as “Real-valued measurability · §5” was not in the list, and its label is not its title. Source: the [arXiv record](https://arxiv.org/abs/2504.13708) and page 25 of the paper.
3. The title and year of the paper by Holy, Lücke and Njegomir were missing or marked as not sourced. Source: the [arXiv record](https://arxiv.org/abs/1708.06103).
4. The dates of the encyclopedia article were missing. Source: [the article](https://plato.stanford.edu/entries/set-theory/).
