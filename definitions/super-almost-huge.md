# Super almost huge cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

In the atlas: Super almost huge. Back to [the index](README.md).

## Definition

A cardinal κ is **super almost huge** if there are [almost huge](almost-huge.md) embeddings with critical point κ and with j(κ) arbitrarily large.

## In terms of embeddings or reflection

For a requested length θ take an embedding with j(κ) > θ. Closure below j(κ) then gives the θ-sequences needed for [supercompactness](supercompact.md).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Almost huge](almost-huge.md). Any witness. Cited: [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33), [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).
- **the same cardinal** is also [Supercompact](supercompact.md). All lengths. Cited: [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).

**What gives this** (direct steps in the list):

- at the same cardinal: [Superhuge](superhuge.md)

## Published sources

- Asaf Karagila, [*Higher compactness (same lecture notes as Large cardinals)*](https://karagila.org/files/LC-2025.pdf#page=33), 2025.
- Joan Bagaria and Philipp Lücke, [*Huge Reflection*](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf) (corrected version; the sources give no year).

Project notes cited by the atlas for this entry: [Later lower bounds](../results/f/columns-and-reflection/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Lower bound: over Peano arithmetic, F gives Σ₁ reflection for a theory that includes ZFC with a proper class of super almost huge cardinals and a proper class of extendible cardinals. Status: draft. Source: [columns and reflection](../results/f/columns-and-reflection/README.md); the theory is [T⁺](t-plus.md) and its strengthenings.
