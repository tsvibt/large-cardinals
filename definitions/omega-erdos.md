# The ω-Erdős property

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: ω-Erdős, α-Erdős. Back to [the index](README.md).

## Definition

The atlas uses a form with closed unbounded sets and regressive colorings. Let C be a closed unbounded subset of κ. A coloring of the nonempty finite subsets of C is *regressive* if the color of a set is below its least element (or is 0). κ has the property if every such coloring has a subset of C of order type ω on which the color depends only on the number of points. Following Baumgartner, an infinite κ with this property is called **an ω-Erdős cardinal**. “The” ω-Erdős cardinal is the least one. It is also the least κ such that every two-coloring of the finite subsets of κ has a set of order type ω on which the color depends only on the number of points (Schmerl, as quoted by Wilson).

For a countable ordinal α > ω, the **α-Erdős** property asks for a set of order type α.

## In terms of embeddings or reflection

It supplies an increasing ω-sequence of ordinals that a given structure cannot tell apart, even with smaller ordinals as parameters (good indiscernibles).

## Remarks

The project's upper bound assumes that the cardinal is also [inaccessible](inaccessible.md). Every ω-Erdős cardinal is inaccessible (Wilson, page 2), so this is no extra assumption. The project's note states the property directly, so that it does not depend on naming conventions. Smaller [ineffable](ineffable.md) cardinals follow.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From ω-Erdős:**

- **implies** [Ineffable](ineffable.md). Smaller witness. Cited: [Erdős cardinals and indiscernibles](https://mathoverflow.net/questions/179661/erd%C5%91s-cardinals-and-ineffable-cardinals), [Friedman · Subtle cardinals and linear orderings](https://www.sciencedirect.com/science/article/pii/S0168007200000191), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).

**From α-Erdős:**

- **implies** ω-Erdős. Truncate the sequence. Cited: [Erdős cardinals and indiscernibles](https://mathoverflow.net/questions/179661/erd%C5%91s-cardinals-and-ineffable-cardinals), [Friedman · Subtle cardinals and linear orderings](https://www.sciencedirect.com/science/article/pii/S0168007200000191).

## Published sources

- MathOverflow question 179661, [*Erdős cardinals and ineffable cardinals*](https://mathoverflow.net/questions/179661/erd%C5%91s-cardinals-and-ineffable-cardinals) (title taken from its address; the second reader could not open the page).
- Trevor Wilson, [*Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*](https://arxiv.org/pdf/1807.02207#page=2), on arXiv since 2018. Page 2 has the definition used here.
- Harvey Friedman, [*Subtle cardinals and linear orderings*](https://www.sciencedirect.com/science/article/pii/S0168007200000191), 2001 (year from the citation index in `literature/`).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Common-source copies](../principles/cs.md)** (CS), Exact and Cover versions. Upper bound: an inaccessible cardinal with this property. Status: checked by a second reader ([summary of two reports](../reviews/2026-12-31-claude-cs-erdos-upper-summary.md)), [Exact](../results/supercompact/exact-and-cover/source-exact.md) and [Cover](../results/supercompact/exact-and-cover/source-cover.md). The lower bound is consistency of the [finite subtlety scheme](finite-subtlety-scheme.md), and it is a draft.

## Corrections by the second reader

1. The page gave the name only to the least cardinal with the property. In the source of this definition every such cardinal is ω-Erdős, and the page's own phrase “an inaccessible cardinal with this property” needs this. Source: [Wilson, page 2](https://arxiv.org/pdf/1807.02207#page=2), following Baumgartner.
2. The page presented inaccessibility as an added assumption. It follows from the property. Source: the same page.
3. The MathOverflow question had a wrong title. Source: its address, which contains the title.
