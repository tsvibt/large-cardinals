# Almost huge cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 4 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Almost huge. Back to [the index](README.md).

## Definition

A cardinal κ is **almost huge** if there is an elementary embedding j from V to a transitive class M with critical point κ such that M contains every sequence of its members of each length strictly below j(κ).

## In terms of embeddings or reflection

The definition is an embedding definition. It can also be given by a tower of measures: an inaccessible λ > κ and a coherent sequence of fine normal κ-complete ultrafilters U_γ on P_κ(γ) for κ ≤ γ < λ, with one further condition. Write j_γ for the embedding given by U_γ and k_{γ,δ} for the factor map from the γ-th ultrapower to the δ-th. The condition is that for all γ < λ and all α with γ ≤ α < j_γ(κ) there is δ with γ ≤ δ < λ and k_{γ,δ}(α) = δ. It makes the limit embedding send κ to λ. Without it, a coherent tower of height λ is not enough for this argument ([Karagila, Theorem 7.14](https://karagila.org/files/LC-2025.pdf#page=42)). The project's drafts speak of an “almost huge tower of height λ”.

## Remarks

At an almost huge κ the [Vopěnka](vopenka.md) property holds, and unboundedly many cardinals below κ have it too.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Vopěnka](vopenka.md). Same κ. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).
- **the same cardinal** is also [Superstrong](superstrong.md). Closure under sequences shorter than the inaccessible image puts every lower rank in M. Cited: [Karagila · Large cardinals, Exercise 7.11](https://karagila.org/files/LC-2025.pdf#page=41).
- **implies** [Two Vopěnkas](vopenka.md). Take κ and a smaller witness. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).
- **unboundedly many below it**, hence a proper class inside its rank: [Vopěnka](vopenka.md). The target sees κ as Vopěnka by agreement on the relevant rank. Reflect κ between each fixed bound and j(κ). Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).

**What gives this** (direct steps in the list):

- at the same cardinal: [Super almost huge](super-almost-huge.md), [Huge](huge.md)

## Published sources

- Asaf Karagila, [*Large cardinals, §7*](https://karagila.org/files/LC-2025.pdf#page=41), 2025. Definition 7.10 and Theorem 7.14; for Vopěnka's principle, Theorem 7.26 ([PDF page 44](https://karagila.org/files/LC-2025.pdf#page=44)). Added detail: lecture notes (standard; not from the project's sources).

Project notes cited by the atlas for this entry: [Joint review](../results/f/exact-structural-reflection/F-new-bounds-referee.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Lower bound: over Peano arithmetic, F implies uniform arithmetic Σ₁ reflection for ZFC with an almost huge cardinal and an extendible cardinal above its target. Status: draft ([almost huge with extendibles](../results/f/exact-structural-reflection/F-almost-huge-with-extendibles.md)), with a [referee report](../results/f/exact-structural-reflection/F-new-bounds-referee.md). Later drafts claim more: see [T⁺](t-plus.md).
- **[Marked Quadruples](../principles/q.md)**, **[Expression colors](../principles/fc.md)** and **[Partial functions](../principles/pf.md)** inherit this bound, because each is argued to imply F (the step from Quadruples to F is **Lean-checked** as the source reports: `q_implies_f_isigma1` in [Statements.lean](../lean/cardinals/Cardinals/Triples/Statements.lean)).
- Nothing at this height is checked in Lean. The highest Lean-checked lower bound for F is the [diagonal Mahlo](diagonal-mahlo.md) statement.

## Corrections by the second reader

1. The tower form left out coherence, the inaccessibility of λ and the condition on the factor maps. Source: [Karagila, Theorem 7.14](https://karagila.org/files/LC-2025.pdf#page=42).
2. “Almost huge implies superstrong” was cited to Martin's Theorems 6.2.6 to 6.2.9. Those that were looked up (6.2.6 to 6.2.8) concern supercompact, superstrong, Shelah and Woodin cardinals, and do not contain this step. Source now given: [Karagila, Exercise 7.11](https://karagila.org/files/LC-2025.pdf#page=41).
3. Brooke-Taylor's Proposition 7 was cited in three places for the step from almost huge to Vopěnka. It only characterizes Vopěnka cardinals. The citation is removed there; the step is [Karagila, Theorem 7.26](https://karagila.org/files/LC-2025.pdf#page=44).
4. The link to Karagila's notes opened at Vopěnka's principle (§7.2). It now opens at the definition of almost huge. Source: [the notes](https://karagila.org/files/LC-2025.pdf).
