# Vopěnka cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 0 corrections.

In the atlas: Vopěnka, Two Vopěnkas, n Vopěnkas · n ≥ 3, Class-many Vopěnkas. Back to [the index](README.md).

## Definition

The project uses the set-sized definition. A cardinal κ is a **Vopěnka cardinal** if it is [inaccessible](inaccessible.md) and, for every collection of κ structures in V_κ in one fixed small language, some member of the collection has an elementary embedding into a different member.

## In terms of embeddings or reflection

**With embeddings.** For each A ⊆ V_κ there is an ordinal α below κ that is extendible for A up to κ: for every η with α < η < κ there is an elementary map from (V_η, ∈, A ∩ V_η) to (V_θ, ∈, A ∩ V_θ) with critical point α, with θ < κ and with the image of α above η. The same α serves every η.

All these maps live inside V_κ.

## Remarks

**Inside V_κ and outside it.** If κ is Vopěnka then V_κ is a model of ZFC with a proper class of [extendible](extendible.md) cardinals. The extendible cardinals it contains are extendible in the sense of V_κ. Nothing is said about V above κ.

**Counting.** “n Vopěnka cardinals” means n distinct ones. Cutting the universe at the largest gives a model with n−1. So each step up in n is a real step in consistency strength, if the theories are consistent.

The [Vopěnka scheme](vopenka-scheme.md) is a different statement, about definable proper classes.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Vopěnka:**

- **the same cardinal** is also [Woodin limit of Woodins](infinitely-many-woodins.md). The Vopěnka test implies Woodinness at κ. Internally the extendibles below κ give unboundedly many Woodins, whose local extender tests are absolute to V. Cited: [Dimopoulos · §§2–3](https://arxiv.org/pdf/1710.05743#page=7), [Brooke-Taylor · Proposition 7](https://arxiv.org/pdf/1003.4707#page=4), [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).
- **a proper class inside its rank V_κ**, in the sense of V_κ: [Extendible](extendible.md). Use the A-extendible characterization below κ and encode an arbitrary lower bound in A. The embedding heights only range below κ. Cited: [Brooke-Taylor · Proposition 7](https://arxiv.org/pdf/1003.4707#page=4).

**From Two Vopěnkas:**

- **implies** Vopěnka. In V and in Vλ. Cited: [Brooke-Taylor · Proposition 7](https://arxiv.org/pdf/1003.4707#page=4), [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).

**From n Vopěnkas · n ≥ 3:**

- **implies** Two Vopěnkas. Choose two. Cited: [Brooke-Taylor · Proposition 7](https://arxiv.org/pdf/1003.4707#page=4).

**From Class-many Vopěnkas:**

- **implies** Two Vopěnkas. Choose two. Cited: [Brooke-Taylor · Proposition 7](https://arxiv.org/pdf/1003.4707#page=4).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Almost huge](almost-huge.md)
- by plain implication: [Almost huge](almost-huge.md)
- unboundedly many below: [Almost huge](almost-huge.md)

## Published sources

- Andrew Brooke-Taylor, [*Proposition 7*](https://arxiv.org/pdf/1003.4707#page=4), 2010 (year of the arXiv number). Added detail: title: Indestructibility of Vopěnka’s Principle (standard; not from the project's sources).
- Asaf Karagila, [*Large cardinals, §7*](https://karagila.org/files/LC-2025.pdf#page=44), 2025. Added detail: lecture notes (standard; not from the project's sources).

Project notes cited by the atlas for this entry: [Greedy words](../results/unf/copying-jumps/Vopenka-greedy-words.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Unique Normal Forms](../principles/unf.md)** (UNF). Upper bound: ZFC with one Vopěnka cardinal proves it. Status: checked by a second reader ([summary of two reports](../reviews/2026-12-31-claude-unf-upper-vopenka-summary.md)), assuming a published theorem of Hamkins. Source: [unique normal forms, section 4](../results/unf/copying-jumps/Normal-forms.md). Whether UNF gives back anything near a Vopěnka cardinal is **open**.
- **[Deletion](../principles/deletion.md)** (D). Upper bound: one Vopěnka cardinal (draft, [Deletion, statement and upper bound](../results/unf/increasing-lists/README.md)). Its best lower bound is at [supercompact](supercompact.md) cardinals.
- **[One infinite jump system](../principles/ji.md)**. Upper bound: one Vopěnka cardinal (draft, [infinite jumps](../results/program/quantifier-tradeoffs/Jumps.md)).
- **[Blocks of copying jumps](../principles/bj.md)**. Upper bound: one Vopěnka cardinal. Status: checked by a second reader ([summary of two reports](../reviews/2026-12-31-claude-bj-upper-vopenka-summary.md)), assuming a published theorem of Hamkins. Source: [blocks, section 2](../results/supercompact/exact-and-cover/Block-jumps.md).
- **[Greedy Words](../principles/gw.md)** with m intervals (GW). Upper bound: m Vopěnka cardinals. Lower bound: consistency of ZFC with m−1. So two intervals lie between two and one. Status: draft, [Greedy words and Vopěnka cardinals](../results/unf/copying-jumps/Vopenka-greedy-words.md). A reformulation: [Greedy Words with swaps](../results/vopenka/greedy-words-swaps/README.md). That it is equivalent over ZFC, for each m, is checked by a second reader ([report](../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md)).
- **[Partial Swaps](../principles/partial-swaps.md#variants), bounded version**. Claimed equivalent over ZFC to consistency of the scheme “at least m Vopěnka cardinals” for each standard m (draft, [Moving words](../results/woodin/partial-swaps/README.md)).
