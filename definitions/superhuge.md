# Superhuge cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 0 corrections.

In the atlas: Superhuge. Back to [the index](README.md).

## Definition

A cardinal κ is **superhuge** if for every ordinal θ there is a huge embedding with critical point κ and j(κ) > θ. In short: [huge](huge.md), with arbitrarily high targets for the same κ.

## In terms of embeddings or reflection

The definition is an embedding definition. Since M is closed under sequences of length j(κ), and j(κ) can be taken as large as one likes, κ is [supercompact](supercompact.md).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Huge](huge.md). Any witness. Cited: [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33), [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).
- **the same cardinal** is also [Supercompact](supercompact.md). All lengths. Cited: [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).
- **the same cardinal** is also [Super almost huge](super-almost-huge.md). Weaken closure at every target while keeping the critical point. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).

## Published sources

- Asaf Karagila, [*Higher compactness (same lecture notes as Large cardinals)*](https://karagila.org/files/LC-2025.pdf#page=33), 2025.

Project notes cited by the atlas for this entry: [F and hugeness](../results/f/f-and-hugeness-explained/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). The draft [HOD and hugeness](../results/f/hod-and-hugeness/README.md) argues that F gives one of two things: Σ₁ reflection for ZFC with a proper class of superhuge cardinals, or Σ₁ reflection for a theory in which the HOD Hypothesis fails. Which one holds is **open**.
- The draft [one huge cardinal and one extension](../results/f/huge-one-extension/README.md) has no proof of F from a superhuge cardinal. It shows why one proposed route is too strong.
