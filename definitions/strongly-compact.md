# Strongly compact cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Strongly compact. Back to [the index](README.md).

## Definition

An uncountable cardinal κ is **strongly compact** if every κ-complete filter on any set extends to a κ-complete ultrafilter. (*κ-complete* means closed under intersections of fewer than κ members.)

## In terms of embeddings or reflection

For every λ ≥ κ there is a fine κ-complete ultrafilter on P_κ(λ). This is the ultrafilter form of [supercompactness](supercompact.md) without normality.

## Remarks

The atlas puts this notion on a side branch and claims only the listed implications. In particular it gives no exact place in the order of consistency strength.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Measurable](measurable.md). Same κ. Cited: [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).
- **implies** [Private · finite degrees](finite-degree-compactness.md). Use the fine ultrafilter characterization at each beth degree. Cited: [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33).

**What gives this** (direct steps in the list):

- at the same cardinal: [Supercompact](supercompact.md)

## Published sources

- Asaf Karagila, [*Lecture Notes: Large Cardinals*, Chapter 6, “Higher compactness”](https://karagila.org/files/LC-2025.pdf#page=33), 2025 (year in the file name; the copy read is dated April 13, 2026).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Team Prices, private version](../principles/pv.md)**. First upper bound: one strongly compact cardinal (draft, [Team prices](../results/supercompact/exact-and-cover/team-prices.md)). Now lower: see [finite degrees of compactness](finite-degree-compactness.md).
- **Cover** was first proved from a strongly compact cardinal (draft, [return maps](../results/supercompact/exact-and-cover/Return-maps.md)). Now lower: see [finite subtlety](finite-subtlety-scheme.md).
- The [pair agreement](../results/supercompact/finite-operations/supercompact-pair-agreement.md) note gives an infinite rule that characterizes strong compactness in one form and supercompactness in another (draft).

## Corrections by the second reader

1. The step to measurable cardinals also cited slides by Holy that do not mention strongly compact cardinals. That citation is removed. Source: [the slides](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf).
2. The title given for Karagila's text was the title of its Chapter 6. Source: the [first page and page 33 of the notes](https://karagila.org/files/LC-2025.pdf#page=33).
