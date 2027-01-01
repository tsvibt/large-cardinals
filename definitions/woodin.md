# Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 0 corrections.

In the atlas: Woodin, Class-many Woodins. Back to [the index](README.md).

## Definition

A cardinal δ is a **Woodin cardinal** if for every A ⊆ V_δ there is a κ < δ that is strong for A up to δ. This means: for every λ with κ < λ < δ there is an elementary embedding j from V to a transitive class M with

- critical point κ and j(κ) > λ,
- V_λ ⊆ M, and
- j(A) ∩ V_λ = A ∩ V_λ.

The same κ must work for all λ below δ.

## In terms of embeddings or reflection

**In the Lean files.** The sentence used there replaces V by ranks. For each A ⊆ V_δ one κ < δ works for every α with κ < α < δ and every ordinal θ > δ, with an elementary map from V_θ into a transitive set. The comparison with the definition above is a paper argument, given in [ONE-WOODIN.md](../lean/replay-windows/ONE-WOODIN.md).

**Inside V_δ.** With all subsets of V_δ as its classes, V_δ satisfies [Ord is Woodin](ord-is-woodin.md).

## Remarks

The measurable cardinals below a Woodin cardinal δ are stationary in δ. Yet δ itself need not be [measurable](measurable.md).

V_δ is a model of ZFC with a proper class of [strong](strong.md) cardinals. They are strong in the sense of V_δ.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Woodin:**

- **implies** [Infinitely many measurables](measurable.md). Choose an increasing sequence of measurables below the Woodin cardinal. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).
- **unboundedly many below it**, hence a proper class inside its rank: [Measurable](measurable.md). The local strength witnesses are unbounded and yield genuine normal measures below the Woodin cardinal. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).
- **a proper class inside its rank V_κ**, in the sense of V_κ: [Strong](strong.md). Use the predicate to impose an arbitrary lower bound. The resulting strongness witnesses cover every height of Vκ. They need not cover heights above κ. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).

**From Class-many Woodins:**

- **implies** [Infinitely many Woodins](infinitely-many-woodins.md). Choose a sequence. Cited: [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).
- **implies** [ω Woodins + measurable](infinitely-many-woodins.md). Choose ω Woodins, then a further Woodin above their supremum. It is a limit of measurables. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Supercompact](supercompact.md), [Woodin limit of Woodins](infinitely-many-woodins.md)
- by plain implication: [Strong & Woodin classes](strong-and-woodin-classes.md), [Infinitely many Woodins](infinitely-many-woodins.md), [n Woodins · fixed n ≥ 2](infinitely-many-woodins.md)
- unboundedly many below: [Woodin limit of Woodins](infinitely-many-woodins.md), [Shelah](shelah.md)

## Published sources

- Thomas Jech, [*Supercompact Cardinals and the Real Line, §34*](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2), year not given in the atlas data. Added detail: chapter of Set Theory, third millennium edition, 2003 (standard; not from the project's sources).
- Joan Bagaria, [*Set Theory (Stanford Encyclopedia of Philosophy), §10*](https://plato.stanford.edu/entries/set-theory/), year not given in the atlas data.
- Peter Koellner and W. Hugh Woodin, [*Large Cardinals from Determinacy*](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=186), Theorem 7.10 (the external input for the lower bound; the sources give no year).

Project notes cited by the atlas for this entry: [Lean · lower](../lean/replay-windows/ONE-WOODIN.md), [Two collapses](../results/unf/copying-jumps/UNF-squares.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Replay Windows](../principles/rw.md)** (RW). Lower bound: over Peano arithmetic, RW implies the consistency of ZFC with one Woodin cardinal. This is **conditional**: it assumes a coded form of the theorem of Koellner and Woodin. Given that assumption, the implication is **Lean-checked**, as the source reports: `W.lower` in [WLower.lean](../lean/replay-windows/Replay/WLower.lean), for the sentence with ranks. The assumption is not proved in Lean. The [paper proof](../results/rw/replay-windows/replay-windows.md) is a draft; a report names one gap in it ([report](../reviews/2026-12-31-claude-rw-lower-one-woodin-summary.md)).
- **[Finite pile](../principles/fp.md)**, **[Conflicting Trees](../principles/et.md)** and **[Three Questions](../principles/3q.md)**. The same conditional lower bound, through equivalences with RW. The equivalences are checked by a second reader ([report](../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md)). The bound is a draft.
- **[Boolean matrix copies](../principles/bm.md)** (BM). Upper bound: one Woodin cardinal suffices (draft). The exact strength claimed is lower: see [Ord is Woodin](ord-is-woodin.md).
- **Selectors**. The third row of [One selector, two selectors, and a color](../results/strong/extender-selectors/extender-selectors.md) proposes a characterization of Woodin cardinals and a finite version (draft).
- **[One public game](../principles/s.md)** came from the same source and is provable in ZFC (draft). See [ZF and ZFC](zf-and-zfc.md).
