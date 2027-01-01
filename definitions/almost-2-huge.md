# Almost 2-huge cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 2 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Almost 2-huge. Back to [the index](README.md).

## Definition

A cardinal κ is **almost 2-huge** if there is an elementary embedding j from V to a transitive class M with critical point κ such that M contains every sequence of its members of each length strictly below κ₂ = j(j(κ)).

## In terms of embeddings or reflection

This still covers sequences of length κ₁ = j(κ), so an almost 2-huge cardinal is [huge](huge.md). The difference from [2-huge](n-huge.md) is only at the length κ₂ itself.

The project's draft gives a set form: a coherent system of fine normal κ-complete ultrafilters on the full power sets of the ordinals ρ with κ ≤ ρ < ν, where κ < λ < ν are inaccessible, with two conditions that make the limit embedding send κ to λ and λ to ν. See §6 of the [draft](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Huge](huge.md). Includes κ₁ closure. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).

**What gives this** (direct steps in the list):

- at the same cardinal: [2-huge](n-huge.md)

## Published sources

The atlas cites no published source for the definition itself, only project notes. The definition is in Karagila's notes, Definition 7.18 ([PDF page 43](https://karagila.org/files/LC-2025.pdf#page=43)). Published sources cited for the relations above:

- Asaf Karagila, [*Large cardinals, §7*](https://karagila.org/files/LC-2025.pdf#page=44), 2025. Added detail: lecture notes (standard; not from the project's sources).

Project notes cited by the atlas for this entry: [Upper draft](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md), [Joint review](../results/f/exact-structural-reflection/F-new-bounds-referee.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Upper bound: ZFC with one almost 2-huge cardinal proves F. Status: checked by a second reader ([summary of two reports](../reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md)), assuming the tree construction in the [upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), which is also checked by a second reader ([report](../reviews/2026-12-31-claude-f-tree-algebra-summary.md)). Source: [the argument](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md). An earlier [referee report](../results/f/exact-structural-reflection/F-new-bounds-referee.md) found no invalid step in the new parts. It did not recheck the older arguments they rest on.
- **[Expression colors](../principles/fc.md)** and **[Partial functions](../principles/pf.md)** are argued to be equivalent to F over Peano arithmetic, so the same bound applies to them (draft; the second equivalence is checked by a second reader (two reports, both by Claude, claude-opus-5-6, [summary](../reviews/2026-12-31-claude-pf-equivalence-alone-summary.md))).
- A weaker hypothesis that still suffices is [rank condition B](rank-condition-b.md).

## Corrections by the second reader

1. The set form used λ and ν without saying what they are. Source: [§6.1 of the draft](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md).
2. A published source for the definition was missing. Source: [Karagila, Definition 7.18](https://karagila.org/files/LC-2025.pdf#page=43).
