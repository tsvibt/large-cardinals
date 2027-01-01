# Almost huge cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

In the atlas: Almost huge. Back to [the index](README.md).

## Definition

A cardinal κ is **almost huge** if there is an elementary embedding j from V to a transitive class M with critical point κ such that M contains every sequence of its members of each length strictly below j(κ).

## In terms of embeddings or reflection

The definition is an embedding definition. It can also be given by a tower of normal measures on P_κ(γ) for γ < λ, where λ is the target (standard; not from the project's sources). The project's drafts speak of an “almost huge tower of height λ”.

## Remarks

At an almost huge κ the [Vopěnka](vopenka.md) property holds, and unboundedly many cardinals below κ have it too.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Vopěnka](vopenka.md). Same κ. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44), [Brooke-Taylor · Proposition 7](https://arxiv.org/pdf/1003.4707#page=4).
- **the same cardinal** is also [Superstrong](superstrong.md). Closure under sequences shorter than the inaccessible image puts every lower rank in M. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44), [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).
- **implies** [Two Vopěnkas](vopenka.md). Κ and a smaller witness. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44), [Brooke-Taylor · Proposition 7](https://arxiv.org/pdf/1003.4707#page=4).
- **unboundedly many below it**, hence a proper class inside its rank: [Vopěnka](vopenka.md). The target sees κ as Vopěnka by agreement on the relevant rank. Reflect κ between each fixed bound and j(κ). Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44), [Brooke-Taylor · Proposition 7](https://arxiv.org/pdf/1003.4707#page=4).

**What gives this** (direct steps in the list):

- at the same cardinal: [Super almost huge](super-almost-huge.md), [Huge](huge.md)

## Published sources

- Asaf Karagila, [*Large cardinals, §7*](https://karagila.org/files/LC-2025.pdf#page=44), 2025. Added detail: lecture notes (standard; not from the project's sources).

Project notes cited by the atlas for this entry: [Joint review](../results/f/exact-structural-reflection/F-new-bounds-referee.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Lower bound: over Peano arithmetic, F implies uniform arithmetic Σ₁ reflection for ZFC with an almost huge cardinal and an extendible cardinal above its target. Status: draft ([almost huge with extendibles](../results/f/exact-structural-reflection/F-almost-huge-with-extendibles.md)), with a [referee report](../results/f/exact-structural-reflection/F-new-bounds-referee.md). Later drafts claim more: see [T⁺](t-plus.md).
- **[Marked Quadruples](../principles/q.md)**, **[Expression colors](../principles/fc.md)** and **[Partial functions](../principles/pf.md)** inherit this bound, because each is argued to imply F (the step from Quadruples to F is **Lean-checked** as the source reports: `q_implies_f_isigma1` in [Statements.lean](../lean/cardinals/Cardinals/Triples/Statements.lean)).
- Nothing at this height is checked in Lean. The highest Lean-checked lower bound for F is the [diagonal Mahlo](diagonal-mahlo.md) statement.
