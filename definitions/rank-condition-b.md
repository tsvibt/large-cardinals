# Rank condition B (a hypothesis of this project)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 0 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Rank condition B. Back to [the index](README.md).

## Definition

B is a single statement made for one proof. It is not a standard large cardinal notion.

There are inaccessible cardinals κ < λ < α < ν < β and an elementary map u from V_α to V_β with critical point κ, u(κ) = λ and u(λ) = ν, such that

1. the supremum of the values u(ξ) for ξ < λ is below α, and
2. V_β satisfies E(κ,λ,ν).

**E(κ,λ,ν)** says: there is one function h on V_λ such that, for arbitrarily large inaccessible heights α′ with λ < α′ < ν, there is an elementary map from V_{α′} to some V_{β′} with β′ inaccessible, with critical point κ, sending κ to λ and λ to ν, and agreeing with h on V_λ.

## In terms of embeddings or reflection

B is stated only with maps between ranks, which are sets. It needs no embedding of the whole universe.

## Remarks

**Place in the hierarchy** (checked by a second reader: two reports, both by Claude, claude-opus-5-6; [summary](../reviews/2026-12-31-claude-f-upper-strength-order-summary.md)). ZFC + B proves that some rank is a model of ZFC with a [huge](huge.md) cardinal. ZFC with an [almost 2-huge](almost-2-huge.md) cardinal proves that some rank is a model of ZFC + B. If the theories are consistent, this puts B strictly between the two in consistency strength.

The project later found weaker sufficient conditions. See [shorter rank embeddings](../results/f/variable-prefixes/README.md) and [rank and extensions](../results/f/rank-and-extensions/README.md). In the first of these notes the letter D names a different hypothesis.

## Published sources

The atlas cites no published source for this entry, only project notes.

Project notes cited by the atlas for this entry: [Upper draft](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md), [Joint review](../results/f/exact-structural-reflection/F-new-bounds-referee.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Upper bound: ZFC + B proves F. Status: checked by a second reader ([summary of two reports](../reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md)), assuming the tree construction in the [upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), which is also checked by a second reader ([report](../reviews/2026-12-31-claude-f-tree-algebra-summary.md)). Source: §7.1 of the [argument](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md); covered by the [referee report](../results/f/exact-structural-reflection/F-new-bounds-referee.md).
