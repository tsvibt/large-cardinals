# The Vopěnka scheme

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 0 corrections.

In the atlas: Vopěnka scheme. Back to [the index](README.md).

## Definition

For each formula there is one axiom. It says: if the formula, with set parameters, defines a proper class of structures in a common set-sized language, then the class contains two distinct structures with an elementary embedding from one into the other.

## In terms of embeddings or reflection

By Bagaria's theorem, as the atlas cites it, the scheme corresponds to having [C⁽ⁿ⁾-extendible](c-n-extendible.md) cardinals for every standard n. With parameters allowed they form a proper class.

## Remarks

The scheme is about V. A [Vopěnka cardinal](vopenka.md) κ makes the scheme true in V_κ.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** [Class-many extendibles](extendible.md). Unbounded witnesses. Cited: [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664), [Brooke-Taylor · Proposition 7](https://arxiv.org/pdf/1003.4707#page=4).
- **a proper class in V** (arbitrarily large ones): [C⁽ⁿ⁾-extendible · n ≥ 2](c-n-extendible.md). For each fixed n, use an ordinal parameter to force the critical point above the given bound in Bagaria’s Theorem 4.12. The scheme allows these parameters. Cited: [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664).
- **a proper class in V** (arbitrarily large ones): [Extendible](extendible.md). The scheme with parameters yields extendibles above each ordinal parameter. Cited: [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664).

## Published sources

- Joan Bagaria, [*C⁽ⁿ⁾-cardinals*](https://arxiv.org/pdf/1908.09664), 2019 (year of the arXiv number).
- Andrew Brooke-Taylor, [*Proposition 7*](https://arxiv.org/pdf/1003.4707#page=4), 2010 (year of the arXiv number). Added detail: title: Indestructibility of Vopěnka’s Principle (standard; not from the project's sources).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- No principle of this project is tied to the full scheme. The *weak* Vopěnka principle does occur in lower bounds: see [Ord is Woodin](ord-is-woodin.md).
