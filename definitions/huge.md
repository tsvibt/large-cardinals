# Huge cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Huge, Class-many huge cardinals. Back to [the index](README.md).

## Definition

A cardinal κ is **huge** if there is an elementary embedding j from V to a transitive class M with critical point κ such that every sequence of members of M of length j(κ) belongs to M.

## In terms of embeddings or reflection

**With an ultrafilter.** For some λ > κ there is a normal fine κ-complete ultrafilter on the subsets of λ that concentrates on the sets of order type κ. The associated embedding sends κ to λ.

## Remarks

If κ is huge, then V_κ is a model of ZFC with a proper class of [extendible](extendible.md) cardinals, as the atlas records. This is a statement about V_κ. It does not say that V itself has extendible cardinals above κ.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Almost huge](almost-huge.md). Weaken closure. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).
- **a proper class inside its rank V_κ**, in the sense of V_κ: [Extendible](extendible.md). Recorded in the project's hierarchy diagram; used only inside the rank. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [2-huge](n-huge.md), [Almost 2-huge](almost-2-huge.md), [Superhuge](superhuge.md)
- a proper class inside the rank of: [2-huge](n-huge.md)

## Published sources

- Asaf Karagila, [*Large cardinals, §7*](https://karagila.org/files/LC-2025.pdf#page=40), 2025. Definition 7.1 and, for the ultrafilter form, Theorem 7.8; for the extendible cardinals inside V_κ, Exercise 7.25 and Theorem 7.26 ([PDF page 44](https://karagila.org/files/LC-2025.pdf#page=44)). Added detail: lecture notes (standard; not from the project's sources).

Project notes cited by the atlas for this entry: [F and hugeness](../results/f/f-and-hugeness-explained/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Two separate questions are **open**: whether ZFC with one huge cardinal proves F, and whether F gives Σ₁ reflection for ZFC with a huge cardinal. Partial results: [normality](../results/f/normality/README.md), [HOD and hugeness](../results/f/hod-and-hugeness/README.md), [one huge cardinal and one extension](../results/f/huge-one-extension/README.md).
- **[Bare Triples](../principles/p.md)** (P) was found by following a huge embedding. It turned out to have a [primitive recursive construction](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md), so it needs no large cardinal. Status: checked by a second reader, assuming parts of earlier notes that are drafts ([report](../reviews/2026-12-31-claude-p-elementary-construction-summary.md)).

## Corrections by the second reader

1. The link to Karagila's notes opened at Vopěnka's principle (§7.2). It now opens at the definition of huge, and the ultrafilter form has its source. Source: [the notes](https://karagila.org/files/LC-2025.pdf).
