# The ω-Erdős property

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

In the atlas: ω-Erdős, α-Erdős. Back to [the index](README.md).

## Definition

The atlas uses a form with closed unbounded sets and regressive colorings. Let C be a closed unbounded subset of κ. A coloring of the nonempty finite subsets of C is *regressive* if the color of a set is below its least element (or is 0). κ has the property if every such coloring has a subset of C of order type ω on which the color depends only on the number of points. The **ω-Erdős cardinal** is the least such κ.

For a countable ordinal α > ω, the **α-Erdős** property asks for a set of order type α.

## In terms of embeddings or reflection

It supplies an increasing ω-sequence of ordinals that a given structure cannot tell apart, even with smaller ordinals as parameters (good indiscernibles).

## Remarks

The project's upper bound assumes that the cardinal is also [inaccessible](inaccessible.md). It states the property directly, so that it does not depend on naming conventions. Smaller [ineffable](ineffable.md) cardinals follow.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From ω-Erdős:**

- **implies** [Ineffable](ineffable.md). Smaller witness. Cited: [Erdős cardinals and indiscernibles](https://mathoverflow.net/questions/179661/erd%C5%91s-cardinals-and-ineffable-cardinals), [Friedman · Subtle cardinals and linear orderings](https://www.sciencedirect.com/science/article/pii/S0168007200000191), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).

**From α-Erdős:**

- **implies** ω-Erdős. Truncate the sequence. Cited: [Erdős cardinals and indiscernibles](https://mathoverflow.net/questions/179661/erd%C5%91s-cardinals-and-ineffable-cardinals), [Friedman · Subtle cardinals and linear orderings](https://www.sciencedirect.com/science/article/pii/S0168007200000191).

## Published sources

- MathOverflow question 179661, [*Erdős cardinals and indiscernibles*](https://mathoverflow.net/questions/179661/erd%C5%91s-cardinals-and-ineffable-cardinals), year not given in the atlas data.
- Harvey Friedman, [*Subtle cardinals and linear orderings*](https://www.sciencedirect.com/science/article/pii/S0168007200000191), 2001 (year from the citation index in `literature/`).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Common-source copies](../principles/cs.md)** (CS), Exact and Cover versions. Upper bound: an inaccessible cardinal with this property. Status: checked by a second reader ([summary of two reports](../reviews/2026-12-31-claude-cs-erdos-upper-summary.md)), [Exact](../results/supercompact/exact-and-cover/source-exact.md) and [Cover](../results/supercompact/exact-and-cover/source-cover.md). The lower bound is consistency of the [finite subtlety scheme](finite-subtlety-scheme.md), and it is a draft.
