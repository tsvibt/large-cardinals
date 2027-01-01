# n-huge cardinals, including 2-huge

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: n-huge · fixed n ≥ 4, 3-huge, 2-huge, Class-many 2-huge cardinals. Back to [the index](README.md).

## Definition

Let n be a positive integer. A cardinal κ is **n-huge** if there is an elementary embedding j from V to a transitive class M with critical point κ such that every sequence of members of M of length κₙ belongs to M. Here κ₀ = κ and κᵢ₊₁ = j(κᵢ).

1-huge is the same as [huge](huge.md). For **2-huge** the length is κ₂ = j(j(κ)).

## In terms of embeddings or reflection

The definition is an embedding definition. The project's Lean files use an equivalent form with one measure for n = 2: uncountable cardinals κ < λ < ν, and a proper fine normal κ-complete ultrafilter on the subsets of ν that concentrates on those X with X of order type λ and X ∩ λ of order type κ.

## Remarks

The measure form is the hypothesis that Lean sees. Holy, Lücke and Njegomir use this form, for every n, as the definition of n-huge, and Karagila states its equivalence with the embedding form as Exercise 7.20. Kanamori, *The Higher Infinite*, Theorem 24.8, is the usual reference (not looked up).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From n-huge · fixed n ≥ 4:**

- **the same cardinal** is also 3-huge. Shorten sequences.

**From 3-huge:**

- **the same cardinal** is also 2-huge. Shorter closure.
- **a proper class inside its rank V_κ**, in the sense of V_κ: 2-huge. Recorded in the project's hierarchy diagram; used only inside the rank. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=43).

**From 2-huge:**

- **the same cardinal** is also [Almost 2-huge](almost-2-huge.md). Weaken closure.
- **the same cardinal** is also [Huge](huge.md). Shorter sequences. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=43).
- **a proper class inside its rank V_κ**, in the sense of V_κ: [Huge](huge.md). Recorded in the project's hierarchy diagram; used only inside the rank. Cited: [Karagila · Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=43).

**What gives one of these** (direct steps in the list):

- by plain implication: [All finite n-huge](finite-hugeness-scheme.md)

## Published sources

Published sources for the definition and for the relations above:

- Asaf Karagila, [*Large cardinals, §7*](https://karagila.org/files/LC-2025.pdf#page=43), 2025, lecture notes. Definition 7.18 is the definition of n-huge. Theorem 7.19 and Exercise 7.21 give the steps inside V_κ.
- Peter Holy, Philipp Lücke and Ana Njegomir, [*Small embedding characterizations for large cardinals*](https://arxiv.org/pdf/1708.06103#page=18), on arXiv since 2017, for the measure form.

Project notes cited by the atlas for this entry: [Finite schemes](../results/laver/root-descent/large-cardinals-and-root-descent.md), [F and hugeness](../results/f/f-and-hugeness-explained/README.md), [Upper review](../results/f/full-domain-triples/reports/F-upper-bound-audit.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F) and **[Marked Quadruples](../principles/q.md)** (Q). Upper bound: ZFC with one 2-huge cardinal proves both. Status: **Lean-checked** for the measure form, as the source reports. Theorems `twoHuge_proves_Q` and `twoHuge_proves_F` in [TwoHuge.lean](../lean/cardinals/Cardinals/Triples/TwoHuge.lean); explained in [TRIPLES.md](../lean/cardinals/TRIPLES.md). The [paper proof](../results/f/full-domain-triples/reports/F-upper-bound-audit.md) is checked by a second reader ([report](../reviews/2026-12-31-claude-f-tree-algebra-summary.md)).
- For F the paper bound is lower: [almost 2-huge](almost-2-huge.md) is enough. Status: checked by a second reader, assuming the tree construction in the [upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), which is also checked by a second reader ([report](../reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md)).
- Delayed deletion: with a two-huge embedding one construction gives three passes, and a fourth pass by that route is **open**. See [two-huge interpolation](../results/delayed-deletion/upper-bound-attempts/DD-interpolation.md).

## Corrections by the second reader

1. The page said that no published source gives the definition. One of its own sources does. Source: [Karagila, Definition 7.18](https://karagila.org/files/LC-2025.pdf#page=43).
2. The links to Karagila's notes opened one page late, at Vopěnka's principle. Source: [the notes](https://karagila.org/files/LC-2025.pdf#page=43).
3. The equivalence with the measure form had no source. Sources: [Karagila, Exercise 7.20](https://karagila.org/files/LC-2025.pdf#page=43) (where the index is off by one: with λₙ the condition describes n-huge); [Holy, Lücke and Njegomir, §6](https://arxiv.org/pdf/1708.06103#page=18).
