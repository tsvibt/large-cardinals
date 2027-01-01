# Super almost huge cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Super almost huge. Back to [the index](README.md).

## Definition

A cardinal κ is **super almost huge** if there are [almost huge](almost-huge.md) embeddings with critical point κ and with j(κ) arbitrarily large.

## In terms of embeddings or reflection

For a requested length θ take an embedding with j(κ) > θ. Closure below j(κ) then gives the θ-sequences needed for [supercompactness](supercompact.md).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Almost huge](almost-huge.md). Any witness. Cited: [Karagila · Large cardinals, Definition 7.10](https://karagila.org/files/LC-2025.pdf#page=41).
- **the same cardinal** is also [Supercompact](supercompact.md). All lengths. Cited: [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).

**What gives this** (direct steps in the list):

- at the same cardinal: [Superhuge](superhuge.md)

## Published sources

- Asaf Karagila, [*Lecture Notes: Large Cardinals*, Chapter 6, “Higher compactness”](https://karagila.org/files/LC-2025.pdf#page=33), 2025 (year in the file name; the copy read is dated April 13, 2026).
- Joan Bagaria and Philipp Lücke, [*Huge Reflection*](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf) (corrected version). Published in Annals of Pure and Applied Logic 174 (2023), no. 1, paper 103171. It does not use the name “super almost huge”. The project uses its Lemma 8.1 to get almost huge cardinals with a given target.
- Monroe Eskew, [*Dense ideals and cardinal arithmetic*](https://arxiv.org/pdf/1901.01160#page=6), Journal of Symbolic Logic 81 (2016), 789–813. Page 6 of the arXiv version defines the notion, by almost huge towers of arbitrarily large height.

Project notes cited by the atlas for this entry: [Later lower bounds](../results/f/columns-and-reflection/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Lower bound: over Peano arithmetic, F gives Σ₁ reflection for a theory that includes ZFC with a proper class of super almost huge cardinals and a proper class of extendible cardinals. Status: draft. Source: [columns and reflection](../results/f/columns-and-reflection/README.md); the theory is [T⁺](t-plus.md) and its strengthenings.

## Corrections by the second reader

1. No source listed here defined the notion: *Huge Reflection* does not use the name. Source for the definition: [Eskew, page 6](https://arxiv.org/pdf/1901.01160#page=6). The year and journal of *Huge Reflection* are added from the [publisher's record](https://doi.org/10.1016/j.apal.2022.103171).
2. The step to almost huge was cited to pages about strongly compact cardinals and about Vopěnka's principle. The definition of almost huge is on another page. Source: [Karagila, Definition 7.10](https://karagila.org/files/LC-2025.pdf#page=41).
3. The title given for Karagila's text was the title of its Chapter 6. Source: the [first page and page 33 of the notes](https://karagila.org/files/LC-2025.pdf#page=33).
